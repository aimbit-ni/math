# SPDX-License-Identifier: MIT
"""Experiment A: cross-model repair of zeroed MLP down_proj blocks.

Usage: exp_a_lazarus_repair.py                          sites 2, 15, 27 and block 14 to 16 -> results_a.json
       PRH_SITES=massive_l11 exp_a_lazarus_repair.py    layer 11 -> results_a_massive_l11.json

Victim  A0 = SmolLM2-135M  (L=30, d=576,  d_ff=1536)
Donor   B  = SmolLM2-360M  (L=32, d=960,  d_ff=2560), independently trained, incompatible width.
Control B_rand = SmolLM2-360M architecture with random init (same tokenizer).

Every repair ends as a closed-form (or briefly fine-tuned) replacement of A.layers[l].mlp.down_proj.weight,
evaluated on a held-out, disjoint evaluation set (PPL, KL(p_A0 || p_model), fractional KL recovery).
"""
import os
import random
import time

import numpy as np
import torch
from transformers import AutoConfig, LlamaForCausalLM

from common import (DEV, HERE, M135, M360, arc_easy, dump_json, eval_lm, greedy_batch, gsm8k, load_model, load_tok,
                    make_chunks, ngram_overlap, now, pymods, ref_logprobs, wikitext)

torch.manual_seed(0); random.seed(0); np.random.seed(0)
T_START = time.perf_counter()
L = 256
SITES = {"early_l2": [2], "mid_l15": [15], "late_l27": [27], "mid_block_14_16": [14, 15, 16]}
EXTRA_SITES = {"massive_l11": [11]}   # U-curve spike found in the first run (layer 11: KL 2.52 when zeroed)
OUT = "results_a.json"
if os.environ.get("PRH_SITES"):        # e.g. PRH_SITES=massive_l11 -> results_a_massive_l11.json
    SITES = {k: v for k, v in {**SITES, **EXTRA_SITES}.items() if k in os.environ["PRH_SITES"].split(",")}
    OUT = f"results_a_{'_'.join(SITES)}.json"
FT_STEPS, FT_BS = 40, 4
LR_TAILKL, LR_LMFT = 1e-4, 1e-3
GRID = [1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 1e-1, 1.0]
R = {"config": dict(victim=M135, donor=M360, device=DEV, seq_len=L, sites=SITES, ft_steps=FT_STEPS, ft_batch=FT_BS,
                    lr_tailkl=LR_TAILKL, lr_lmft=LR_LMFT, ridge_grid_rel=GRID, dtype=f"float32 forward ({DEV}), float64 solves (CPU)")}
TIMES = {}


def log(*a):
    print(f"[{time.perf_counter() - T_START:7.1f}s]", *a, flush=True)


# ============================================================================ data
tok = load_tok()
t = now()
CAL_SRC = {"wikitext_train": wikitext("train"), "gsm8k_train": gsm8k("train"), "arc_easy_train": arc_easy("train"),
           "python_stdlib_cal(fractions,calendar)": pymods(["fractions.py", "calendar.py"])}
EVAL_SRC = {"python_algorithms(heapq,bisect,graphlib,colorsys)": pymods(["heapq.py", "bisect.py", "graphlib.py", "colorsys.py"]),
            "math_derivations(gsm8k_test)": gsm8k("test"),
            "encyclopedic_prose(wikitext2_test)": wikitext("test")}
cal_ids = torch.cat([make_chunks(tok, d, 12, L) for d in CAL_SRC.values()])      # 48 x 256 = 12288 tokens
EV_PER = 6
eval_ids = torch.cat([make_chunks(tok, d, EV_PER, L) for d in EVAL_SRC.values()])  # 18 x 256 = 4608 tokens
EV_DOM = list(EVAL_SRC.keys())
ov, tot = ngram_overlap(cal_ids, eval_ids, 13)
R["data"] = dict(cal_tokens=cal_ids.numel(), cal_sources=list(CAL_SRC), eval_tokens=eval_ids.numel(), eval_domains=EV_DOM,
                 eval_tokens_per_domain=EV_PER * L, shared_13grams_cal_eval=ov, eval_13grams=tot)
hold = torch.zeros(cal_ids.shape[0], dtype=torch.bool); hold[::5] = True          # 10 chunks for lambda / layer selection
ROW_HOLD = hold[:, None].expand(-1, L).reshape(-1)
log("data", R["data"])

# ============================================================================ models
t = now()
A = load_model(M135)
B = load_model(M360)
torch.manual_seed(1234)
with torch.device(DEV):
    Brand = LlamaForCausalLM(AutoConfig.from_pretrained(M360)).eval()   # random init (HF default N(0, 0.02))
for p in Brand.parameters():
    p.requires_grad_(False)
TIMES["load_models_s"] = now() - t
cA, cB = A.config, B.config
R["models"] = {n: dict(layers=c.num_hidden_layers, d=c.hidden_size, d_ff=c.intermediate_size, heads=c.num_attention_heads,
                       kv_heads=c.num_key_value_heads, vocab=c.vocab_size, params=sum(p.numel() for p in m.parameters()))
               for n, c, m in [("A0_SmolLM2-135M", cA, A), ("B_SmolLM2-360M", cB, B), ("B_rand", cB, Brand)]}
W0 = {k: A.model.layers[k].mlp.down_proj.weight.detach().clone() for k in range(cA.num_hidden_layers)}
log("models loaded", TIMES["load_models_s"])


def set_W(k, W):
    A.model.layers[k].mlp.down_proj.weight.data.copy_(W.to(DEV, torch.float32))


def restore_all():
    for k, W in W0.items():
        set_W(k, W)


# ============================================================================ activation capture
@torch.inference_mode()
def capture(model, ids, spec, bs=8):
    """spec: dict kind->layers, kinds in {z (down_proj input), delta (MLP output), u (pre-MLP residual), h (block output)}."""
    store, hooks, layers = {}, [], model.model.layers
    for kind, ls in spec.items():
        for l in ls:
            store[(kind, l)] = []
            if kind in ("z", "delta"):
                def fn(mod, inp, out, kind=kind, l=l):
                    v = inp[0] if kind == "z" else out
                    store[(kind, l)].append(v.reshape(-1, v.shape[-1]).float().cpu())
                hooks.append(layers[l].mlp.down_proj.register_forward_hook(fn))
            elif kind == "u":
                def fn(mod, inp, l=l):
                    store[("u", l)].append(inp[0].reshape(-1, inp[0].shape[-1]).float().cpu())
                hooks.append(layers[l].post_attention_layernorm.register_forward_pre_hook(fn))
            elif kind == "h":
                def fn(mod, inp, out, l=l):
                    o = out[0] if isinstance(out, tuple) else out
                    store[("h", l)].append(o.reshape(-1, o.shape[-1]).float().cpu())
                hooks.append(layers[l].register_forward_hook(fn))
    for i in range(0, ids.shape[0], bs):
        model(ids[i:i + bs].to(DEV))
    for h in hooks:
        h.remove()
    return {k: torch.cat(v) for k, v in store.items()}


t = now()
nA, nB = cA.num_hidden_layers, cB.num_hidden_layers
site_layers = sorted({k for s in SITES.values() for k in s})
need_A = sorted({k - j for s in SITES.values() for k in s for j in (0, 1, 2, 3) if k - j >= 0})
cand = lambda k: range(max(0, round(k * (nB - 1) / (nA - 1)) - 3), min(nB, round(k * (nB - 1) / (nA - 1)) + 4))
need_B = sorted({j for k in need_A for c in cand(k) for j in (c - 1, c, c + 1, c + 2) if 0 <= j < nB})
need_Bh = sorted({c for k in site_layers for c in cand(k)})
capA = capture(A, cal_ids, {"delta": need_A, "z": site_layers, "u": site_layers, "h": site_layers})
capB = capture(B, cal_ids, {"delta": need_B, "h": need_Bh})
capR = capture(Brand, cal_ids, {"delta": need_B})
capA_ev = capture(A, eval_ids, {"delta": site_layers, "u": site_layers, "h": site_layers})
capB_ev = capture(B, eval_ids, {"delta": need_B})
TIMES["capture_activations_s"] = now() - t
log("captured activations", TIMES["capture_activations_s"])

# ============================================================================ closed-form solvers (float64, CPU)
D64 = torch.float64


def r2(pred, Y):
    return float(1 - ((pred - Y) ** 2).sum() / ((Y - Y.mean(0)) ** 2).sum())


def spd_solve(A, B):
    Lc, info = torch.linalg.cholesky_ex(A)
    if int(info) != 0:
        return torch.linalg.solve(A, B)
    return torch.cholesky_solve(B, Lc)


class Ridge:
    """Affine ridge map X->Y; lambda (relative to mean eigenvalue = trace/d) selected on held-out calibration chunks.
    Solved by Cholesky in float64 on CPU."""

    def __init__(self, X, Y, hold=ROW_HOLD, shuffle=False, fit_full=True):
        X, Y = X.to(D64), Y.to(D64)
        if shuffle:
            g = torch.Generator().manual_seed(7)
            X = X[torch.randperm(X.shape[0], generator=g)]
        tr, va = ~hold, hold
        mx, my = X[tr].mean(0), Y[tr].mean(0)
        Xc = X[tr] - mx
        G, Bm = Xc.T @ Xc, Xc.T @ (Y[tr] - my)
        I = torch.eye(G.shape[0], dtype=D64)
        sc = G.diagonal().mean()
        best = None
        for g_ in GRID:
            Wt = spd_solve(G + g_ * sc * I, Bm)
            s = r2((X[va] - mx) @ Wt + my, Y[va])
            if best is None or s > best[1]:
                best = (g_, s)
        self.lam_rel, self.r2_holdout = best
        if not fit_full:
            return
        self.mx, self.my = X.mean(0), Y.mean(0)
        Xc = X - self.mx
        G = Xc.T @ Xc
        self.W = spd_solve(G + self.lam_rel * G.diagonal().mean() * I, Xc.T @ (Y - self.my))

    def __call__(self, X):
        return ((X.to(D64) - self.mx) @ self.W + self.my).float()


def _msqrt(C, inv):
    ev, V = torch.linalg.eigh(C)
    ev = ev.clamp(min=1e-12)
    return (V * (ev ** (-0.5 if inv else 0.5))) @ V.T


class Procrustes:
    """Whitened orthogonal Procrustes: Q in O(d_A, d_B) (semi-orthogonal) between whitened deltas."""

    def __init__(self, X, Y, shrink=1e-2):
        X, Y = X.to(D64), Y.to(D64)
        self.mx, self.my = X.mean(0), Y.mean(0)
        Xc, Yc = X - self.mx, Y - self.my
        Cx, Cy = Xc.T @ Xc / len(X), Yc.T @ Yc / len(Y)
        Cx = Cx + shrink * Cx.diagonal().mean() * torch.eye(Cx.shape[0], dtype=D64)
        Cy = Cy + shrink * Cy.diagonal().mean() * torch.eye(Cy.shape[0], dtype=D64)
        self.Wx, self.Cy_half = _msqrt(Cx, True), _msqrt(Cy, False)
        Wy = _msqrt(Cy, True)
        U, S, Vh = torch.linalg.svd((Yc @ Wy).T @ (Xc @ self.Wx), full_matrices=False)
        self.Q = U @ Vh                                                       # (d_A, d_B), Q Q^T = I
        self.canon_corr_top5 = (S[:5] / len(X)).tolist()

    def __call__(self, X):
        return (((X.to(D64) - self.mx) @ self.Wx) @ self.Q.T @ self.Cy_half + self.my).float()


def fit_wdown(Z, Y, hold=ROW_HOLD):
    """W* = Y^T Z (Z^T Z + lam I)^-1  (down_proj has no bias); lam selected on held-out cal rows (Cholesky, float64)."""
    Z, Y = Z.to(D64), Y.to(D64)
    tr, va = ~hold, hold
    G, Bm = Z[tr].T @ Z[tr], Z[tr].T @ Y[tr]
    I = torch.eye(G.shape[0], dtype=D64)
    sc = G.diagonal().mean()
    best = None
    for g_ in GRID:
        Wt = spd_solve(G + g_ * sc * I, Bm)
        e = float(((Z[va] @ Wt - Y[va]) ** 2).mean())
        if best is None or e < best[1]:
            best = (g_, e)
    G = Z.T @ Z
    W = spd_solve(G + best[0] * G.diagonal().mean() * I, Z.T @ Y).T
    return W.float(), best[0]


def win(cap, l, n):
    """3 consecutive donor layers centred at l (window shifted inside [0, n-1] at the edges)."""
    c = min(max(l, 1), n - 2)
    return torch.cat([cap[("delta", j)] for j in (c - 1, c, c + 1)], 1)


# ============================================================================ evaluation helpers
t = now()
REF = ref_logprobs(A, eval_ids)
TIMES["ref_logprobs_s"] = now() - t


def metrics(ce, kl):
    out = {"ppl": float(ce.mean().exp()), "kl": float(kl.mean()) if kl is not None else None, "per_domain": {}}
    for i, d in enumerate(EV_DOM):
        s = slice(i * EV_PER, (i + 1) * EV_PER)
        out["per_domain"][d] = {"ppl": float(ce[s].mean().exp()), "kl": float(kl[s].mean()) if kl is not None else None}
    return out


def evaluate(pre_batch=None):
    ce, kl = eval_lm(A, eval_ids, REF, pre_batch=pre_batch)
    return metrics(ce, kl)


GEN_PROMPTS = ["def binary_search(arr, target):\n    \"\"\"Return the index of target in the sorted list arr, or -1.\"\"\"",
               "Question: A train travels 180 km in 3 hours. What is its average speed in km per hour?\nAnswer:",
               "The French Revolution was a period of"]


def gens():
    return greedy_batch(A, tok, GEN_PROMPTS, max_new=40)


intact = evaluate()
R["intact"] = intact
R["intact_generations"] = gens()
log("intact", intact["ppl"])

# ============================================================================ U-curve scan (zero one down_proj at a time)
t = now()
ucurve = []
for k in range(nA):
    set_W(k, torch.zeros_like(W0[k]))
    m = evaluate()
    ucurve.append(dict(layer=k, ppl=m["ppl"], kl=m["kl"]))
    set_W(k, W0[k])
TIMES["ucurve_scan_s"] = now() - t
R["ucurve_single_layer_down_proj_zeroed"] = ucurve
log("U-curve", [round(u["kl"], 3) for u in ucurve])

# ============================================================================ skip-stream dominance & donor-layer selection
skip = {}
for k in site_layers:
    u, h, dl = capA[("u", k)], capA[("h", k)], capA[("delta", k)]
    skip[k] = dict(mean_norm2_ratio_u_over_h=float(((u ** 2).sum(1) / (h ** 2).sum(1)).mean()),
                   mean_norm2_ratio_delta_over_h=float(((dl ** 2).sum(1) / (h ** 2).sum(1)).mean()),
                   median_norm2_ratio_u_over_h=float(((u ** 2).sum(1) / (h ** 2).sum(1)).median()))
R["skip_stream_dominance"] = skip


DONOR_LAYER, DONOR_SCAN = {}, {}
sel_needed = sorted(set(site_layers) | {s[0] - 1 for s in SITES.values()} | {s[0] - j for s in SITES.values() for j in (2, 3)})
sel_needed = [k for k in sel_needed if k >= 0]
t = now()
for k in sel_needed:
    scores = {}
    for lp in cand(k):
        scores[lp] = Ridge(capB[("delta", lp)], capA[("delta", k)], fit_full=False).r2_holdout
    DONOR_LAYER[k] = max(scores, key=scores.get)
    DONOR_SCAN[k] = scores
TIMES["donor_layer_selection_s"] = now() - t
R["donor_layer_selection"] = {str(k): dict(chosen=DONOR_LAYER[k], heldout_cal_r2=DONOR_SCAN[k]) for k in sel_needed}
log("donor layers", DONOR_LAYER)


# ============================================================================ repair methods
def predictor(method, k, site):
    """Returns (Yhat_cal [N,576] fn(U_current), Yhat_eval for diagnostics or None, info dict). Uses only allowed data."""
    lp = DONOR_LAYER[k]
    Ytrue = capA[("delta", k)]
    info = {"donor_layer": lp}
    if method == "oracle_backup_delta":
        return (lambda U: Ytrue), None, info
    if method in ("delta_ridge_1layer", "shuffled_donor_1layer"):
        T = Ridge(capB[("delta", lp)], Ytrue, shuffle=method.startswith("shuffled"))
        info.update(lam_rel=T.lam_rel, r2_holdout_cal=T.r2_holdout)
        return (lambda U: T(capB[("delta", lp)])), T(capB_ev[("delta", lp)]), info
    if method == "delta_procrustes_whitened":
        T = Procrustes(capB[("delta", lp)], Ytrue)
        info.update(top5_whitened_singular=T.canon_corr_top5)
        return (lambda U: T(capB[("delta", lp)])), T(capB_ev[("delta", lp)]), info
    if method == "delta_ridge_3window":
        T = Ridge(win(capB, lp, nB), Ytrue)
        info.update(lam_rel=T.lam_rel, r2_holdout_cal=T.r2_holdout)
        return (lambda U: T(win(capB, lp, nB))), T(win(capB_ev, lp, nB)), info
    if method == "random_donor_1layer":
        T = Ridge(capR[("delta", lp)], Ytrue)
        info.update(lam_rel=T.lam_rel, r2_holdout_cal=T.r2_holdout)
        return (lambda U: T(capR[("delta", lp)])), None, info
    if method == "random_donor_3window":
        T = Ridge(win(capR, lp, nB), Ytrue)
        info.update(lam_rel=T.lam_rel, r2_holdout_cal=T.r2_holdout)
        return (lambda U: T(win(capR, lp, nB))), None, info
    if method == "self_context_ridge":
        state = {}

        def f(U):
            state["T"] = Ridge(U, Ytrue)
            info.update(lam_rel=state["T"].lam_rel, r2_holdout_cal=state["T"].r2_holdout)
            return state["T"](U)
        return f, None, info
    if method == "full_residual_ridge":
        T = Ridge(capB[("h", lp)], capA[("h", k)])
        info.update(lam_rel=T.lam_rel, r2_holdout_cal_on_h=T.r2_holdout)
        hb = T(capB[("h", lp)])
        return (lambda U: hb - U), None, info
    if method.startswith("backup_free"):
        # calibrate T only on intact layers BELOW the damaged site (observable in the damaged model), never on h_l^{A0}
        top = site[0] - 1
        pairs = [top] if method == "backup_free_lm1" else [j for j in (top - 2, top - 1, top) if j >= 0]
        X = torch.cat([win(capB, DONOR_LAYER[j], nB) for j in pairs])
        Y = torch.cat([capA[("delta", j)] for j in pairs])
        hold_rows = torch.cat([ROW_HOLD for _ in pairs])
        T = Ridge(X, Y, hold=hold_rows)
        lp_k = min(nB - 2, DONOR_LAYER[top] + (k - top))
        info.update(calib_layers_A=pairs, donor_layer=lp_k, lam_rel=T.lam_rel, r2_holdout_cal_at_calib_layers=T.r2_holdout)
        return (lambda U: T(win(capB, lp_k, nB))), T(win(capB_ev, lp_k, nB)), info
    raise ValueError(method)


def closed_form_repair(method, site):
    """Sequential closed-form repair of all layers in the site. Returns dict k->W, info, solve_time."""
    for k in site:
        set_W(k, torch.zeros_like(W0[k]))
    Ws, infos, solve_t, Yhats_cal, Yev = {}, {}, 0.0, {}, {}
    for i, k in enumerate(site):
        if i == 0:
            Z, U = capA[("z", k)], capA[("u", k)]           # upstream intact -> same as damaged model
        else:
            c = capture(A, cal_ids, {"z": [k], "u": [k]})   # partially repaired model state
            Z, U = c[("z", k)], c[("u", k)]
        t0 = time.perf_counter()
        f, yev, info = predictor(method, k, site)
        Yhat = f(U)
        W, lam = fit_wdown(Z, Yhat)
        solve_t += time.perf_counter() - t0
        info["wdown_lam_rel"] = lam
        info["cal_r2_Yhat_vs_true_delta"] = r2(Yhat.double(), capA[("delta", k)].double()) if i == 0 else None
        if yev is not None:
            info["eval_r2_T_vs_true_delta"] = r2(yev.double(), capA_ev[("delta", k)].double())
        info["rel_weight_err_vs_W0"] = float((W - W0[k].cpu()).norm() / W0[k].cpu().norm())
        Ws[k], infos[k], Yhats_cal[k], Yev[k] = W, info, Yhat, yev
        set_W(k, W)
    return Ws, infos, solve_t, Yhats_cal, Yev


def finetune(site, mode, init, teacher_Y=None):
    """mode='tailkl': label-free KL(teacher||student), teacher = A with donor-predicted delta injected at site.
       mode='lmft'  : next-token CE on calibration text (no donor)."""
    params = []
    for k in site:
        w = A.model.layers[k].mlp.down_proj.weight
        w.data.copy_(init[k].to(DEV))
        w.requires_grad_(True)
        params.append(w)
    opt = torch.optim.Adam(params, lr=LR_TAILKL if mode == "tailkl" else LR_LMFT)
    inject = {}
    hooks = []
    if mode == "tailkl":
        for k in site:
            def fn(mod, inp, out, k=k):
                if inject.get("on"):
                    return inject[k]
            hooks.append(A.model.layers[k].mlp.register_forward_hook(fn))
    g = torch.Generator().manual_seed(11)
    losses = []
    for step in range(FT_STEPS):
        idx = torch.randint(0, cal_ids.shape[0], (FT_BS,), generator=g)
        x = cal_ids[idx].to(DEV)
        if mode == "tailkl":
            with torch.no_grad():
                for k in site:
                    inject[k] = teacher_Y[k].view(cal_ids.shape[0], L, -1)[idx].to(DEV)
                inject["on"] = True
                tlp = A(x).logits.float().log_softmax(-1)
                inject["on"] = False
            slp = A(x).logits.float().log_softmax(-1)
            loss = (tlp.exp() * (tlp - slp)).sum(-1).mean()
        else:
            loss = A(x, labels=x).loss
        opt.zero_grad(); loss.backward(); opt.step()
        losses.append(float(loss))
    for h in hooks:
        h.remove()
    Ws = {}
    for k, w in zip(site, params):
        w.requires_grad_(False)
        Ws[k] = w.detach().cpu().clone()
    return Ws, losses


def hotswap_eval(site, Yev):
    """Diagnostic: inject T(delta^B) at runtime (needs B at inference; NOT a weight repair)."""
    state, hooks = {}, []
    for k in site:
        Yk = Yev[k].view(eval_ids.shape[0], L, -1)

        def fn(mod, inp, out, k=k, Yk=Yk):
            return Yk[state["i"]:state["i"] + state["b"]].to(DEV)
        hooks.append(A.model.layers[k].mlp.register_forward_hook(fn))

    def pre(i, b):
        state["i"], state["b"] = i, b
    m = evaluate(pre)
    for h in hooks:
        h.remove()
    return m


CF_METHODS = ["oracle_backup_delta", "shuffled_donor_1layer", "random_donor_1layer", "random_donor_3window",
              "self_context_ridge", "full_residual_ridge", "delta_ridge_1layer", "delta_procrustes_whitened",
              "delta_ridge_3window", "backup_free_lm1", "backup_free_pooled3"]
GEN_METHODS = {"damaged", "oracle_backup_delta", "shuffled_donor_1layer", "delta_ridge_3window", "backup_free_lm1",
               "tailkl_ft_from_3window", "lm_ft_no_donor"}

R["sites"] = {}
for sname, site in SITES.items():
    log(f"=== site {sname} {site}")
    S = {"layers": site, "methods": {}}
    restore_all()
    for k in site:
        set_W(k, torch.zeros_like(W0[k]))
    dam = evaluate()
    S["methods"]["damaged"] = dict(metrics=dam, repair_s=0.0, generations=gens())
    kl_d = dam["kl"]

    def record(name, m, rt, info=None, ws=None):
        m["kl_recovery_pct"] = 100 * (1 - m["kl"] / kl_d)
        e = dict(metrics=m, repair_s=rt, info=info)
        if name in GEN_METHODS:
            e["generations"] = gens()
        S["methods"][name] = e
        log(f"  {name:28s} ppl={m['ppl']:9.3f} kl={m['kl']:.4f} rec={m['kl_recovery_pct']:7.2f}%  t={rt:.3f}s")

    cache_ws, cache_y, cache_yev = {}, {}, {}
    for meth in CF_METHODS:
        restore_all()
        Ws, infos, st, Yc, Yev = closed_form_repair(meth, site)
        record(meth, evaluate(), st, {str(k): v for k, v in infos.items()})
        cache_ws[meth], cache_y[meth], cache_yev[meth] = Ws, Yc, Yev
    # runtime injection diagnostic
    restore_all()
    m = hotswap_eval(site, cache_yev["delta_ridge_3window"])
    m["kl_recovery_pct"] = 100 * (1 - m["kl"] / kl_d)
    S["methods"]["diag_runtime_donor_injection_3window"] = dict(metrics=m, repair_s=None,
                                                                info="T(delta^B) injected at inference; requires running B; not a weight repair")
    log(f"  diag_runtime_injection       ppl={m['ppl']:9.3f} kl={m['kl']:.4f} rec={m['kl_recovery_pct']:7.2f}%")
    # tail-KL (label-free) from the 3-window local-MSE solution, teacher = donor-predicted deltas
    restore_all()
    t0 = now()
    Ws, losses = finetune(site, "tailkl", cache_ws["delta_ridge_3window"], cache_y["delta_ridge_3window"])
    rt = now() - t0 + S["methods"]["delta_ridge_3window"]["repair_s"]
    for k in site:
        set_W(k, Ws[k])
    record("tailkl_ft_from_3window", evaluate(), rt, {"loss_first_last": [losses[0], losses[-1]], "steps": FT_STEPS})
    # tail-KL from backup-free init with backup-free teacher (fully backup-free + label-free)
    restore_all()
    t0 = now()
    Ws, losses = finetune(site, "tailkl", cache_ws["backup_free_lm1"], cache_y["backup_free_lm1"])
    rt = now() - t0 + S["methods"]["backup_free_lm1"]["repair_s"]
    for k in site:
        set_W(k, Ws[k])
    record("backup_free_lm1_plus_tailkl", evaluate(), rt, {"loss_first_last": [losses[0], losses[-1]], "steps": FT_STEPS})
    # same-data LM fine-tuning, no donor, from zero
    restore_all()
    t0 = now()
    Ws, losses = finetune(site, "lmft", {k: torch.zeros_like(W0[k]).cpu() for k in site})
    rt = now() - t0
    for k in site:
        set_W(k, Ws[k])
    record("lm_ft_no_donor", evaluate(), rt, {"loss_first_last": [losses[0], losses[-1]], "steps": FT_STEPS})
    R["sites"][sname] = S
    restore_all()

TIMES["total_s"] = time.perf_counter() - T_START
R["timings"] = TIMES
dump_json(R, f"{HERE}/{OUT}")
log(f"done; wrote {OUT}", TIMES)
