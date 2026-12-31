# SPDX-License-Identifier: MIT
"""Experiment B: can several tiny (135M) specialists on a shared residual stream compete with a 2.69x larger model?

Usage: exp_b_hive_btx_federation.py             full run -> results_b.json
       SMOKE=1 exp_b_hive_btx_federation.py     quick check of the pipeline -> results_b_smoke.json
The generated Python functions of the code benchmark are executed in a subprocess with a time limit but
without a sandbox.

Backbone SmolLM2-135M. Three specialists adapt ONLY the MLPs of layers 8..22 (embeddings, attention, norms,
layers 0..7 and 23..29 frozen => shared residual coordinates, Q = I). Systems compared:
 B0 base 135M | B1 permuted weight merge (math + permuted code) | B1c aligned 2-way merge (control)
 B2 dense 3-way average | B3 output-logit ensemble (and probability mixture) | B4 layer-wise top-2 mixture of experts
 B5 SmolLM2-360M reference.
"""
import copy
import os
import random
import re
import subprocess
import sys
import tempfile
import time

import numpy as np
import torch
import torch.nn as nn

from common import (DEV, HERE, M135, M360, arc_easy, arc_items, arc_prompt, dump_json, eval_lm, greedy_batch, gsm8k,
                    gsm8k_qa, load_model, load_tok, make_chunks, ngram_overlap, now, pymods, token_stream)

torch.manual_seed(0); random.seed(0); np.random.seed(0)
T_START = time.perf_counter()
MID = list(range(8, 23))
STEPS, BS, SEQ, LR = 160, 8, 128, 3e-4
EVAL_CHUNKS, EL = 24, 256
TOPK, TAU = 2, 0.1
SMOKE = bool(os.environ.get("SMOKE"))
if SMOKE:   # tiny pipeline check only; writes results_b_smoke.json, never results_b.json
    STEPS, EVAL_CHUNKS = 3, 2
R = {"config": dict(backbone=M135, reference=M360, adapted_layers=MID, steps=STEPS, batch=BS, seq=SEQ, lr=LR,
                    optimizer="AdamW(0.9,0.95), wd=0, 10-step warmup + cosine", eval_chunks_per_domain=EVAL_CHUNKS,
                    eval_seq=EL, moe_top_k=TOPK, router_tau=TAU, device=DEV, dtype="float32")}
TIMES = {}


def log(*a):
    print(f"[{time.perf_counter() - T_START:7.1f}s]", *a, flush=True)


# ============================================================================ data
tok = load_tok()
CODE_TRAIN = ["difflib.py", "_pydatetime.py", "random.py", "calendar.py", "ipaddress.py", "shlex.py", "fnmatch.py",
              "functools.py", "copy.py", "pprint.py", "csv.py", "base64.py", "queue.py", "_strptime.py", "string.py",
              "numbers.py", "_pydecimal.py", "tokenize.py", "glob.py", "posixpath.py", "reprlib.py", "dataclasses.py",
              "operator.py", "fractions.py", "textwrap.py"]
CODE_TEST = ["statistics.py", "heapq.py", "bisect.py", "graphlib.py", "colorsys.py"]
assert not set(CODE_TRAIN) & set(CODE_TEST)
train_docs = {"math": gsm8k("train"), "code": pymods(CODE_TRAIN), "science": arc_easy("train")}
test_docs = {"math": gsm8k("test"), "code": pymods(CODE_TEST), "science": arc_easy("test")}
streams = {d: torch.tensor(token_stream(tok, v, 400_000)) for d, v in train_docs.items()}
evals = {d: make_chunks(tok, v, EVAL_CHUNKS, EL) for d, v in test_docs.items()}
R["data"] = {"train_tokens_available": {d: len(s) for d, s in streams.items()},
             "train_tokens_seen_per_expert": STEPS * BS * SEQ,
             "eval_tokens_per_domain": EVAL_CHUNKS * EL,
             "code_train_modules": CODE_TRAIN, "code_test_modules": CODE_TEST,
             "shared_13grams_train_vs_test": {d: ngram_overlap(streams[d], evals[d], 13) for d in streams}}
log("data", R["data"])

# ---- composite cross-domain benchmark: Python code that solves physics / math equations (hand-written, with tests)
H = "import math\n\n"
TASKS = [
    ("kinetic_energy", "mass, velocity", "Return the kinetic energy in joules of a body with mass in kg and velocity in m/s.",
     "    return 0.5 * mass * velocity ** 2\n", ["abs(kinetic_energy(2, 3) - 9.0) < 1e-9", "abs(kinetic_energy(10, 0)) < 1e-12"]),
    ("momentum", "mass, velocity", "Return the linear momentum (kg*m/s) of a body.",
     "    return mass * velocity\n", ["momentum(3, 4) == 12"]),
    ("gravitational_force", "m1, m2, r", "Return Newton's gravitational force in newtons between masses m1 and m2 (kg) at distance r (m). Use G = 6.674e-11.",
     "    G = 6.674e-11\n    return G * m1 * m2 / r ** 2\n", ["abs(gravitational_force(1e3, 1e3, 1.0) - 66.74e-6) < 1e-9"]),
    ("free_fall_distance", "t, g=9.81", "Return the distance in meters fallen from rest after t seconds.",
     "    return 0.5 * g * t ** 2\n", ["abs(free_fall_distance(2) - 19.62) < 1e-9"]),
    ("free_fall_time", "height, g=9.81", "Return the time in seconds for an object to fall from rest through the given height in meters.",
     "    return math.sqrt(2 * height / g)\n", ["abs(free_fall_time(19.62) - 2.0) < 1e-9"]),
    ("pendulum_period", "length, g=9.81", "Return the period in seconds of a simple pendulum of the given length in meters.",
     "    return 2 * math.pi * math.sqrt(length / g)\n", ["abs(pendulum_period(9.81) - 2 * math.pi) < 1e-9"]),
    ("ohms_law_current", "voltage, resistance", "Return the electric current in amperes using Ohm's law.",
     "    return voltage / resistance\n", ["abs(ohms_law_current(12, 4) - 3.0) < 1e-12"]),
    ("electrical_power", "voltage, current", "Return the electrical power in watts.",
     "    return voltage * current\n", ["electrical_power(5, 2) == 10"]),
    ("density", "mass, volume", "Return the density of an object given its mass and volume.",
     "    return mass / volume\n", ["abs(density(10, 4) - 2.5) < 1e-12"]),
    ("average_speed", "distance, time", "Return the average speed given the total distance and the total time.",
     "    return distance / time\n", ["abs(average_speed(180, 3) - 60) < 1e-12"]),
    ("celsius_to_fahrenheit", "celsius", "Convert a temperature from degrees Celsius to degrees Fahrenheit.",
     "    return celsius * 9 / 5 + 32\n", ["abs(celsius_to_fahrenheit(100) - 212) < 1e-9", "abs(celsius_to_fahrenheit(0) - 32) < 1e-9"]),
    ("quadratic_roots", "a, b, c", "Return the two real roots of a*x**2 + b*x + c = 0 as a tuple (smaller, larger).",
     "    d = math.sqrt(b * b - 4 * a * c)\n    r1 = (-b - d) / (2 * a)\n    r2 = (-b + d) / (2 * a)\n    return (min(r1, r2), max(r1, r2))\n",
     ["tuple(round(v, 9) for v in quadratic_roots(1, -3, 2)) == (1.0, 2.0)"]),
    ("hypotenuse", "a, b", "Return the length of the hypotenuse of a right triangle with legs a and b.",
     "    return math.sqrt(a * a + b * b)\n", ["abs(hypotenuse(3, 4) - 5) < 1e-12"]),
    ("circle_area", "radius", "Return the area of a circle with the given radius.",
     "    return math.pi * radius ** 2\n", ["abs(circle_area(2) - 4 * math.pi) < 1e-12"]),
    ("arithmetic_series_sum", "first, last, n", "Return the sum of an arithmetic series with n terms, first term first and last term last.",
     "    return n * (first + last) / 2\n", ["abs(arithmetic_series_sum(1, 100, 100) - 5050) < 1e-9"]),
    ("compound_interest", "principal, rate, years", "Return the account balance after compounding the principal annually at the given rate for a number of years.",
     "    return principal * (1 + rate) ** years\n", ["abs(compound_interest(1000, 0.1, 2) - 1210) < 1e-6"]),
    ("projectile_range", "speed, angle_deg, g=9.81", "Return the horizontal range in meters of a projectile launched on flat ground with the given speed (m/s) and angle in degrees.",
     "    return speed ** 2 * math.sin(2 * math.radians(angle_deg)) / g\n", ["abs(projectile_range(10, 45) - 100 / 9.81) < 1e-9"]),
    ("work_done", "force, distance", "Return the work in joules done by a constant force (N) acting along a distance (m).",
     "    return force * distance\n", ["work_done(5, 3) == 15"]),
    ("total_cost", "price_per_item, quantity, discount", "Return the total price for quantity items at price_per_item after applying a fractional discount (e.g. 0.2 for 20%).",
     "    return price_per_item * quantity * (1 - discount)\n", ["abs(total_cost(10, 3, 0.2) - 24) < 1e-9"]),
    ("ideal_gas_pressure", "n, temperature, volume, R=8.314", "Return the pressure in pascals of n moles of an ideal gas at the given temperature (K) and volume (m^3).",
     "    return n * R * temperature / volume\n", ["abs(ideal_gas_pressure(1, 300, 1) - 2494.2) < 1e-6"]),
    ("spring_force", "k, x", "Return the magnitude of the force in newtons exerted by a spring with constant k (N/m) stretched by x meters.",
     "    return k * x\n", ["spring_force(200, 0.5) == 100"]),
    ("acceleration", "v0, v1, t", "Return the constant acceleration of a body whose speed changes from v0 to v1 in t seconds.",
     "    return (v1 - v0) / t\n", ["abs(acceleration(0, 20, 4) - 5) < 1e-12"]),
]
# prompt ends right after the docstring; the newline+indent belongs to the completion (natural BPE boundary)
COMP = [dict(name=n, prompt=f'{H}def {n}({a}):\n    """{doc}"""', ref="\n" + ref, tests=tests) for n, a, doc, ref, tests in TASKS]
GSM_Q = gsm8k_qa("test")[:40]
ARC_TEST = arc_items("test")[:150]
if SMOKE:
    GSM_Q, ARC_TEST, COMP = GSM_Q[:3], ARC_TEST[:5], COMP[:3]

# ============================================================================ specialists
base = load_model(M135)
PER_LAYER_MLP = sum(p.numel() for p in base.model.layers[8].mlp.parameters())
N135 = sum(p.numel() for p in base.parameters())


def mlp_state(m):
    return {k: {n: p.detach().clone() for n, p in m.model.layers[k].mlp.named_parameters()} for k in MID}


def load_mlp_state(m, st):
    for k in MID:
        for n, p in m.model.layers[k].mlp.named_parameters():
            p.data.copy_(st[k][n])


def train_expert(dom, seed):
    m = load_model(M135)
    params = [p for k in MID for p in m.model.layers[k].mlp.parameters()]
    for p in params:
        p.requires_grad_(True)
    opt = torch.optim.AdamW(params, lr=LR, betas=(0.9, 0.95), weight_decay=0.0)
    sched = torch.optim.lr_scheduler.LambdaLR(opt, lambda s: min(1, (s + 1) / 10) * (0.1 + 0.9 * 0.5 * (1 + np.cos(np.pi * s / STEPS))))
    s = streams[dom]
    g = torch.Generator().manual_seed(seed)
    losses = []
    m.train()
    for step in range(STEPS):
        idx = torch.randint(0, len(s) - SEQ - 1, (BS,), generator=g)
        x = torch.stack([s[i:i + SEQ] for i in idx]).to(DEV)
        loss = m(x, labels=x).loss
        opt.zero_grad(); loss.backward(); opt.step(); sched.step()
        losses.append(float(loss))
    m.eval()
    for p in params:
        p.requires_grad_(False)
    return m, losses


experts, TR = {}, {}
for i, dom in enumerate(["math", "code", "science"]):
    t = now()
    experts[dom], losses = train_expert(dom, 100 + i)
    TR[dom] = dict(seconds=now() - t, loss_first10=float(np.mean(losses[:10])), loss_last10=float(np.mean(losses[-10:])))
    log("trained expert", dom, TR[dom])
R["expert_training"] = TR
# verify that the shared bus is untouched (all non-MLP-8..22 params identical to base)
diff = 0.0
for dom, m in experts.items():
    for (n1, p1), (n2, p2) in zip(base.named_parameters(), m.named_parameters()):
        if not any(f"layers.{k}.mlp." in n1 for k in MID):
            diff = max(diff, float((p1 - p2).abs().max()))
R["shared_bus_max_abs_param_diff"] = diff
ST = {d: mlp_state(m) for d, m in experts.items()}


# ============================================================================ composed systems
def merged_model(states, weights=None):
    m = copy.deepcopy(base)
    weights = weights or [1 / len(states)] * len(states)
    avg = {k: {n: sum(w * s[k][n] for w, s in zip(weights, states)) for n in states[0][k]} for k in MID}
    load_mlp_state(m, avg)
    return m


def permute_state(st, seed):
    g = torch.Generator().manual_seed(seed)
    out = {}
    for k in MID:
        pi = torch.randperm(st[k]["gate_proj.weight"].shape[0], generator=g).to(DEV)
        out[k] = {"gate_proj.weight": st[k]["gate_proj.weight"][pi], "up_proj.weight": st[k]["up_proj.weight"][pi],
                  "down_proj.weight": st[k]["down_proj.weight"][:, pi]}
    return out


ST_code_perm = permute_state(ST["code"], 999)
code_perm = copy.deepcopy(base); load_mlp_state(code_perm, ST_code_perm)
with torch.inference_mode():
    xb = evals["code"][:4].to(DEV)
    perm_maxdiff = float((experts["code"](xb).logits - code_perm(xb).logits).abs().max())
    perm_maxlogit = float(experts["code"](xb).logits.abs().max())
R["permutation_invariance_check"] = dict(max_abs_logit_diff=perm_maxdiff, max_abs_logit=perm_maxlogit)
log("permuted code expert functional diff", perm_maxdiff)
del code_perm


class Router(nn.Module):
    def __init__(self, kind, centroids=None, mean=None, lin=None):
        super().__init__()
        self.kind, self.c, self.mu, self.lin = kind, centroids, mean, lin

    def forward(self, x):
        if self.kind == "cosine":
            xc = x - self.mu
            return (xc / xc.norm(dim=-1, keepdim=True).clamp(min=1e-6)) @ self.c.T / TAU
        return self.lin(x)


class HiveMoE(nn.Module):
    """Token-level top-k mixture of the specialists' MLPs for one layer (dense compute, sparse gate)."""

    def __init__(self, mlps, router):
        super().__init__()
        self.mlps, self.router, self.stats = nn.ModuleList(mlps), router, None

    def forward(self, x):
        s = self.router(x.float())
        top = s.topk(TOPK, -1)
        gate = torch.zeros_like(s).scatter(-1, top.indices, top.values.softmax(-1))
        if self.stats is not None:
            self.stats.append(top.indices[..., 0].reshape(-1).cpu())
        outs = torch.stack([m(x) for m in self.mlps], -2)
        return (outs * gate[..., None].to(outs.dtype)).sum(-2)


# router fitting data: base-model MLP inputs on held-in TRAIN windows of each domain (never test data)
@torch.inference_mode()
def mlp_inputs(model, ids, layers):
    st, hs = {k: [] for k in layers}, []
    for k in layers:
        hs.append(model.model.layers[k].mlp.register_forward_pre_hook(lambda mod, inp, k=k: st[k].append(inp[0].reshape(-1, inp[0].shape[-1]).float())))
    for i in range(0, ids.shape[0], 8):
        model(ids[i:i + 8].to(DEV))
    for h in hs:
        h.remove()
    return {k: torch.cat(v) for k, v in st.items()}


t = now()
g = torch.Generator().manual_seed(5)
rwin = {}
for dom, s in streams.items():
    # 48 random windows x 128 tokens per domain from the TRAINING stream (32 fit the router, 16 validate it)
    idx = torch.randint(0, len(s) - SEQ - 1, (48,), generator=g)
    rwin[dom] = torch.stack([s[i:i + SEQ] for i in idx])
feats = {dom: mlp_inputs(base, w, MID) for dom, w in rwin.items()}
DOMS = ["math", "code", "science"]
routers_cos, routers_lin, router_acc = {}, {}, {}
for k in MID:
    X = torch.cat([feats[d][k] for d in DOMS]).clone()
    y = torch.cat([torch.full((feats[d][k].shape[0],), i) for i, d in enumerate(DOMS)]).to(DEV)
    n_tr = {d: int(feats[d][k].shape[0] * 32 / 48) for d in DOMS}          # 32 windows fit, 16 windows validate
    tr_mask = torch.cat([torch.arange(feats[d][k].shape[0]) < n_tr[d] for d in DOMS]).to(DEV)
    mu = X[tr_mask].mean(0)
    C = torch.stack([(X[tr_mask & (y == i)] - mu).mean(0) for i in range(3)])
    C = C / C.norm(dim=-1, keepdim=True)
    routers_cos[k] = Router("cosine", C, mu)
    lin = nn.Linear(X.shape[1], 3).to(DEV)
    opt = torch.optim.Adam(lin.parameters(), lr=1e-2, weight_decay=1e-4)
    for _ in range(300):
        loss = nn.functional.cross_entropy(lin(X[tr_mask]), y[tr_mask])
        opt.zero_grad(); loss.backward(); opt.step()
    for p in lin.parameters():
        p.requires_grad_(False)
    routers_lin[k] = Router("linear", lin=lin)
    with torch.no_grad():
        router_acc[k] = dict(cosine=float((routers_cos[k](X[~tr_mask]).argmax(-1) == y[~tr_mask]).float().mean()),
                             linear=float((routers_lin[k](X[~tr_mask]).argmax(-1) == y[~tr_mask]).float().mean()))
TIMES["router_fit_s"] = now() - t
R["router_token_domain_accuracy_on_heldout_train_windows"] = {str(k): v for k, v in router_acc.items()}
log("routers fitted", {k: router_acc[k] for k in (8, 15, 22)})


def moe_model(routers):
    m = copy.deepcopy(base)
    for k in MID:
        m.model.layers[k].mlp = HiveMoE([copy.deepcopy(experts[d].model.layers[k].mlp) for d in DOMS], routers[k])
    return m.eval()


# ============================================================================ evaluation
def ppl_domain(models, ids, combine="logits"):
    if isinstance(models, list):
        def lf(x):
            lgs = [m(x).logits.float() for m in models]
            if combine == "logits":
                return torch.stack(lgs).mean(0)
            return torch.logsumexp(torch.stack([l.log_softmax(-1) for l in lgs]), 0)
        ce, _ = eval_lm(None, ids, logits_fn=lf)
    else:
        ce, _ = eval_lm(models, ids)
    return float(ce.mean().exp())


@torch.inference_mode()
def completion_logprob(models, prompts, conts, combine="logits", bs=16):
    """Sum log p(cont | prompt) for each pair (prompt & continuation tokenised separately and concatenated)."""
    if not isinstance(models, list):
        models = [models]
    out = []
    for i in range(0, len(prompts), bs):
        P = [tok.encode(p) for p in prompts[i:i + bs]]
        Cc = [tok.encode(c) for c in conts[i:i + bs]]
        seqs = [p + c for p, c in zip(P, Cc)]
        T = max(map(len, seqs))
        ids = torch.full((len(seqs), T), tok.pad_token_id)
        att = torch.zeros((len(seqs), T), dtype=torch.long)
        for j, s in enumerate(seqs):          # right padding here (positions start at 0 for every row)
            ids[j, :len(s)] = torch.tensor(s); att[j, :len(s)] = 1
        ids, att = ids.to(DEV), att.to(DEV)
        lgs = [m(input_ids=ids, attention_mask=att).logits.float() for m in models]
        if len(lgs) == 1:
            lp = lgs[0].log_softmax(-1)
        elif combine == "logits":
            lp = torch.stack(lgs).mean(0).log_softmax(-1)
        else:
            lp = torch.logsumexp(torch.stack([l.log_softmax(-1) for l in lgs]), 0) - np.log(len(lgs))
        for j, (p, c) in enumerate(zip(P, Cc)):
            pos = torch.arange(len(p) - 1, len(p) + len(c) - 1, device=DEV)
            out.append((float(lp[j, pos, torch.tensor(c, device=DEV)].sum()), len(c)))
    return out


def run_code(prompt, completion, tests):
    lines, body = completion.split("\n"), []
    for ln in lines:
        if ln.strip() and not ln.startswith((" ", "\t")):
            break
        body.append(ln)
    code = prompt + "\n".join(body) + "\n\n" + "\n".join(f"assert {t}" for t in tests) + "\n"
    with tempfile.TemporaryDirectory() as d:
        try:
            r = subprocess.run([sys.executable, "-I", "-c", code], cwd=d, capture_output=True, timeout=5)
            return r.returncode == 0, "\n".join(body).rstrip()
        except subprocess.TimeoutExpired:
            return False, "\n".join(body).rstrip()


def gsm_answer(text):
    m = re.search(r"####\s*(-?[\d,\.]+)", text)
    if m:
        return m.group(1).replace(",", "").rstrip(".")
    nums = re.findall(r"-?\d[\d,]*\.?\d*", text.split("Question:")[0])
    return nums[-1].replace(",", "").rstrip(".") if nums else None


def evaluate_system(name, models, active, combine="logits", moe=None, light=False):
    t = now()
    res = {"active_params_per_token": active}
    res["ppl"] = {d: ppl_domain(models, ids, combine) for d, ids in evals.items()}
    lp = completion_logprob(models, [c["prompt"] for c in COMP], [c["ref"] for c in COMP], combine)
    res["ppl"]["composite_code_physics"] = float(np.exp(-sum(a for a, _ in lp) / sum(n for _, n in lp)))
    # ARC-Easy test accuracy (likelihood of each answer option, mean per token)
    P, Cc, owner = [], [], []
    for qi, it in enumerate(ARC_TEST):
        for l, tx in zip(it["labels"], it["texts"]):
            P.append(arc_prompt(it)); Cc.append(f" {l}) {tx}"); owner.append(qi)
    sc = completion_logprob(models, P, Cc, combine)
    best = {}
    for (s, n), qi, c in zip(sc, owner, Cc):
        if qi not in best or s / n > best[qi][0]:
            best[qi] = (s / n, c.split(")")[0].strip())
    res["arc_easy_test_acc"] = float(np.mean([best[qi][1] == it["key"] for qi, it in enumerate(ARC_TEST)]))
    if light:   # PPL + ARC only
        res["eval_seconds"] = now() - t
        R["systems"][name] = res
        log(f"{name:34s} active={active/1e6:6.1f}M ppl={ {k: round(v, 3) for k, v in res['ppl'].items()} } arc={res['arc_easy_test_acc']:.3f} (light)")
        return res
    # composite: greedy code generation, executed with python3
    gens = greedy_batch(models, tok, [c["prompt"] for c in COMP], max_new=64, combine=combine)
    passed, samples = 0, {}
    for c, gtxt in zip(COMP, gens):
        ok, body = run_code(c["prompt"], gtxt, c["tests"])
        passed += ok
        samples[c["name"]] = dict(passed=ok, body=body)
    res["composite_exec_pass"] = passed
    res["composite_exec_total"] = len(COMP)
    res["composite_samples"] = samples
    # GSM8K test greedy exact-match (first 40)
    gg = greedy_batch(models, tok, [f"Question: {q}\nAnswer:" for q, _ in GSM_Q], max_new=100, combine=combine)
    corr = [gsm_answer(g) == a.split("####")[-1].strip().replace(",", "") for g, (_, a) in zip(gg, GSM_Q)]
    res["gsm8k_test40_greedy_acc"] = float(np.mean(corr))
    res["gsm8k_samples"] = [dict(q=GSM_Q[i][0], gen=gg[i].split("\nQuestion:")[0][:400], correct=bool(corr[i])) for i in range(3)]
    if moe is not None:
        res["routing_top1_share"] = moe()
    res["eval_seconds"] = now() - t
    R["systems"][name] = res
    log(f"{name:34s} active={active/1e6:6.1f}M ppl={ {k: round(v, 3) for k, v in res['ppl'].items()} } "
        f"arc={res['arc_easy_test_acc']:.3f} exec={passed}/{len(COMP)} gsm={res['gsm8k_test40_greedy_acc']:.3f} ({res['eval_seconds']:.0f}s)")
    return res


R["systems"] = {}
evaluate_system("B0_base_135M", base, N135)
for d in DOMS:
    evaluate_system(f"specialist_{d}_135M", experts[d], N135)
m = merged_model([ST["math"], ST_code_perm]); evaluate_system("B1_permuted_merge_math+code_perm", m, N135); del m
m = merged_model([ST["math"], ST["code"]]); evaluate_system("B1c_aligned_merge_math+code", m, N135); del m
m = merged_model([ST[d] for d in DOMS]); evaluate_system("B2_dense_avg_3experts", m, N135); del m
ens = [experts[d] for d in DOMS]
evaluate_system("B3_logit_ensemble_3x135M", ens, 3 * N135, combine="logits")
evaluate_system("B3p_prob_mixture_3x135M", ens, 3 * N135, combine="prob", light=True)
ACTIVE_MOE = N135 + (TOPK - 1) * PER_LAYER_MLP * len(MID)
for rname, routers in [("cosine", routers_cos), ("linear", routers_lin)]:
    m = moe_model(routers)

    def stats_fn(m=m):
        out = {}
        for d, ids in evals.items():
            for k in MID:
                m.model.layers[k].mlp.stats = []
            eval_lm(m, ids[:6])
            sh = []
            for k in MID:
                idx = torch.cat(m.model.layers[k].mlp.stats)
                sh.append(torch.bincount(idx, minlength=3).float() / len(idx))
                m.model.layers[k].mlp.stats = None
            out[d] = dict(zip(DOMS, torch.stack(sh).mean(0).tolist()))
        return out
    evaluate_system(f"B4_hive_moe_top2_{rname}_router", m, ACTIVE_MOE, moe=stats_fn)
    del m
big = load_model(M360)
evaluate_system("B5_SmolLM2-360M", big, sum(p.numel() for p in big.parameters()))
R["param_accounting"] = dict(base_135M=N135, mlp_params_per_layer=PER_LAYER_MLP, moe_active=ACTIVE_MOE,
                             moe_total_stored=N135 + (len(DOMS) - 1) * PER_LAYER_MLP * len(MID))
TIMES["total_s"] = time.perf_counter() - T_START
R["timings"] = TIMES
dump_json(R, f"{HERE}/results_b{'_smoke' if SMOKE else ''}.json")
log(f"done; wrote results_b{'_smoke' if SMOKE else ''}.json")
