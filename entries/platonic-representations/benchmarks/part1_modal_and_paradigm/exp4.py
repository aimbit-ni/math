# SPDX-License-Identifier: MIT
"""Experiment 4: weight-space canonicalisation and single-backbone merging. Usage: exp4.py theta|width|hive|latency"""
import json
import os
import sys
import time

import numpy as np
import torch
from joblib import Parallel, delayed

import platonic_v2 as P
from common import ROOT, bootstrap_ci, build, feats, load_topics, predict, rownorm, train_probe, wit_items
from exp2 import anchors, labels

LAYER = 18            # Qwen3.5 layer for the MLP study, fixed beforehand
ACTS = {"relu": torch.relu, "gelu": torch.nn.functional.gelu}


def corpus(model, layer):
    """All three domains; 7 classes = 5 Wikipedia topics + math + science."""
    k = wit_items()
    X = torch.cat([feats(model, "wit", layer)[k], feats(model, "gsm8k", layer), feats(model, "arc", layer)])
    return X, np.r_[load_topics()[k], np.full(400, 5), np.full(400, 6)]


def split(y, seed=0, test=0.3):
    from sklearn.model_selection import train_test_split

    return train_test_split(np.arange(len(y)), test_size=test, stratify=y, random_state=seed)


# ------------------------------------------------------------------ (a) theta
def train_mlp(X, y, act, seed, h=128, epochs=40):
    """1024 -> 128 -> 7. The seed sets both the initialisation and the batch order."""
    torch.manual_seed(seed)
    net = torch.nn.Sequential(torch.nn.Linear(X.shape[1], h), torch.nn.ReLU() if act == "relu" else torch.nn.GELU(),
                              torch.nn.Linear(h, 7))
    opt = torch.optim.AdamW(net.parameters(), lr=1e-3, weight_decay=1e-2)
    for _ in range(epochs):
        for b in torch.randperm(len(X)).split(64):
            opt.zero_grad()
            torch.nn.functional.cross_entropy(net(X[b]), y[b]).backward()
            opt.step()
    return tuple(p.detach().double() for p in (net[0].weight, net[0].bias, net[2].weight, net[2].bias))


def theta_pair(act, s, h=128):
    torch.set_num_threads(1)
    X, y = corpus("qwen", LAYER)
    tr, te = split(y)
    X = (X - X[tr].mean(0)) / X[tr].std(0)
    yt, T = torch.as_tensor(y), P.ThetaCanonicalizer(ACTS[act])
    p1, p2 = (train_mlp(X[tr].float(), yt[tr], act, 2 * s + k, h) for k in (0, 1))

    def score(p):
        L = T.forward(p, X[te])
        return dict(acc=float((L.argmax(1) == yt[te]).double().mean()), loss=float(torch.nn.functional.cross_entropy(L, yt[te])))

    q = T.canonicalize(p1, p2, X[tr])                    # permutation: exact symmetry
    W, b = T.transport_head(p1, p2, X[tr])               # orthogonal gauge on the output head only
    head = (p1[0], p1[1], (p1[2] + W) / 2, (p1[3] + b) / 2)
    r = dict(theta1=score(p1), theta2=score(p2), naive=score(T.interpolate(p1, p2)), canonical=score(T.interpolate(p1, q)),
             orthogonal_head_merge=score(head), logit_ensemble=None,
             permutation_function_gap=float((T.forward(q, X[te]) - T.forward(p2, X[te])).abs().max()),
             distance_ratio=T.distance(q, p1) / T.distance(p2, p1),
             effective_rank_before=P.effective_rank(p2[0] - p1[0]), effective_rank_after=P.effective_rank(q[0] - p1[0]),
             path_naive=[score(T.interpolate(p1, p2, t)) for t in np.linspace(0, 1, 11)],
             path_canonical=[score(T.interpolate(p1, q, t)) for t in np.linspace(0, 1, 11)])
    L = (T.forward(p1, X[te]) + T.forward(p2, X[te])) / 2
    r["logit_ensemble"] = dict(acc=float((L.argmax(1) == yt[te]).double().mean()), loss=float(torch.nn.functional.cross_entropy(L, yt[te])))
    return r


def agg(rows):
    f = rows[0]
    if isinstance(f, dict):
        return {k: agg([r[k] for r in rows]) for k in f}
    if isinstance(f, list):
        return [agg([r[i] for r in rows]) for i in range(len(f))]
    return dict(mean=float(np.mean(rows)), std=float(np.std(rows)), min=float(np.min(rows)), max=float(np.max(rows)))


def theta(n=10):
    out = {}
    for act in ACTS:
        rows = Parallel(n_jobs=4)(delayed(theta_pair)(act, s) for s in range(n))
        out[act] = agg(rows)
    return dict(pairs=n, layer=LAYER, **out)


def width():
    """Where does the naive midpoint start to collapse? Same protocol, narrower hidden layers."""
    keys = ("theta1", "theta2", "naive", "canonical", "orthogonal_head_merge", "distance_ratio")
    out = {}
    for h in (4, 8, 16, 32, 64):
        rows = Parallel(n_jobs=4)(delayed(theta_pair)("relu", s, h) for s in range(10))
        out[str(h)] = agg([{k: r[k] for k in keys} for r in rows])
    return out


# ------------------------------------------------------------------ (b) hive
def hive_one(task, seed):
    """Heads trained on their own brain; translator fitted on 400 Wikipedia captions only (Experiment 2)."""
    torch.set_num_threads(2)
    cfg = json.load(open(f"{ROOT}/results/exp2_config.json"))["whitened"]
    XA, y = corpus("qwen", cfg["x_layer"])
    XB, _ = corpus("diff", cfg["y_layer"])
    if task != "seven_way_topic":
        idx, y = labels()[0][task]
        XA, XB = XA[len(wit_items()) + idx], XB[len(wit_items()) + idx]
    XA, XB = rownorm(XA, cfg["rownorm"]), rownorm(XB, cfg["rownorm"])
    i, _ = anchors()
    t = build("whitened", cfg["hp"]).fit(rownorm(feats("qwen", "wit", cfg["x_layer"]), cfg["rownorm"])[i],
                                         rownorm(feats("diff", "wit", cfg["y_layer"]), cfg["rownorm"])[i])
    tr, te = split(y, seed)
    (WA, bA, cl), (WB, bB, _) = train_probe(XA[tr], y[tr], seed), train_probe(XB[tr], y[tr], seed)
    H = (*P.HiveMerger(t).merge(WA, bA, WB, bB), cl)
    ens = cl[((XA[te] @ WA.T + bA + XB[te] @ WB.T + bB) / 2).argmax(1).numpy()]
    hv = predict(H, XA[te])
    ok = lambda p: (p == y[te]).astype(float)
    return dict(test_rows=te, head_A_alone=ok(predict((WA, bA, cl), XA[te])), head_B_alone_needs_brain_B=ok(predict((WB, bB, cl), XB[te])),
                transplanted_B_only=ok(predict((*t.pullback_linear_head(WB, bB), cl), XA[te])),
                naive_weight_average=ok(predict(((WA + WB) / 2, (bA + bB) / 2, cl), XA[te])),
                two_brain_ensemble=ok(ens), hive=ok(hv), hive_agrees_with_ensemble=(hv == ens).astype(float),
                majority=ok(np.full(len(te), np.bincount(y[tr]).argmax())))


def hive(seeds=10):
    out = {}
    for task in ("seven_way_topic", "arc_easy_vs_challenge", "gsm8k_4plus_steps"):
        rows = Parallel(n_jobs=4)(delayed(hive_one)(task, s) for s in range(seeds))
        out[task] = {k: dict(mean=float(np.mean([r[k].mean() for r in rows])), std=float(np.std([r[k].mean() for r in rows]))) for k in rows[0] if k != "test_rows"}
        for k in ("head_A_alone", "two_brain_ensemble"):
            per_item = {}                       # average over seeds per item first: items recur across seeds
            for r in rows:
                for i, v in zip(r["test_rows"], r["hive"] - r[k]):
                    per_item.setdefault(int(i), []).append(v)
            d = [np.mean(v) for v in per_item.values()]
            out[task][f"hive_minus_{k}"] = dict(mean=float(np.mean(d)), ci=bootstrap_ci(d), n_items=len(d))
    return dict(seeds=seeds, tasks=out)


def latency(bs=16, reps=15):
    """ms per batch on the default device, float32, 16 real GSM8K prompts. Conditions are interleaved because the GPU is shared."""
    from assets import DEFAULT_DEVICE, load_diffusion, load_gsm8k, load_qwen35

    texts = [r["text"] for r in load_gsm8k(bs)]
    (ma, ta), (mb, tb) = load_qwen35(), load_diffusion()
    enc = [t(texts, return_tensors="pt", padding=True).to(DEFAULT_DEVICE) for t in (ta, tb)]
    head = torch.randn(1024, 7, device=DEFAULT_DEVICE)

    @torch.no_grad()
    def run(m, e):
        h = m(input_ids=e.input_ids, attention_mask=e.attention_mask, use_cache=False).last_hidden_state
        w = e.attention_mask[..., None].float()
        return (h * w).sum(1) / w.sum(1) @ head

    cond = {"hive_brain_A_only": lambda: run(ma, enc[0]).cpu(), "brain_B_only": lambda: run(mb, enc[1]).cpu(),
            "two_brain_ensemble": lambda: (run(ma, enc[0]) + run(mb, enc[1])).cpu()}
    t = {k: [] for k in cond}
    for r in range(reps + 2):
        for k, f in cond.items():
            s = time.perf_counter()
            f()
            if r >= 2:
                t[k].append((time.perf_counter() - s) * 1e3)
    size = lambda m: sum(p.numel() * p.element_size() for p in m.parameters()) / 2 ** 30
    return dict(batch=bs, tokens=[int(e.input_ids.shape[1]) for e in enc], reps=reps,
                ms={k: dict(median=float(np.median(v)), min=min(v)) for k, v in t.items()},
                weights_GiB=dict(brain_A=size(ma), brain_B=size(mb)), load_average_1min=os.getloadavg()[0])


if __name__ == "__main__":
    part = sys.argv[1]
    json.dump({"theta": theta, "width": width, "hive": hive, "latency": latency}[part](), open(f"{ROOT}/results/exp4_{part}.json", "w"), indent=1)
