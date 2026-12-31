# SPDX-License-Identifier: MIT
"""Experiment 2: autoregressive Qwen3.5 -> diffusion LLM, fitted on Wikipedia captions only."""
import json
import sys

import numpy as np
import torch
from scipy.stats import spearmanr
from sklearn.metrics import roc_auc_score

import platonic_v2 as P
from assets import load_arc, load_gsm8k
from common import (DIFF_LAYERS, METHODS, QWEN_LAYERS, ROOT, bootstrap_ci, build, feats, fit_latency_ms, load_topics,
                    mrr, predict, rownorm, select, train_probe, wit_items)

A, B = "qwen", "diff"


def anchors(n=400, seed=0):
    """Domain A: `n` random Wikipedia captions, and inner folds that hold out one topic each."""
    idx = np.sort(np.random.default_rng(seed).permutation(wit_items())[:n])
    y = load_topics()[idx]
    return idx, [(idx[y != t], idx[y == t]) for t in range(5)]


def stack(model, layer, norm):
    return rownorm(torch.cat([feats(model, "gsm8k", layer), feats(model, "arc", layer)]), norm)


def labels():
    g, a = load_gsm8k(), load_arc()
    steps = np.array([r["steps"] for r in g])
    n = len(g)
    return {"math_vs_science": (np.arange(2 * n), np.r_[np.zeros(n, int), np.ones(n, int)]),
            "arc_easy_vs_challenge": (np.arange(n, 2 * n), np.array([r["hard"] for r in a])),
            "gsm8k_4plus_steps": (np.arange(n), (steps >= 4).astype(int))}, (np.arange(n), steps.astype(float))


def ridge_head(X, y):
    """Scalar regression head in native coordinates, ridge strength by generalised CV."""
    from sklearn.linear_model import RidgeCV

    X = np.asarray(X)
    mu, sd = X.mean(0), X.std(0) + 1e-6
    r = RidgeCV(np.logspace(0, 6, 13)).fit((X - mu) / sd, y)
    w = r.coef_ / sd
    return torch.as_tensor(w[None]), torch.as_tensor([r.intercept_ - w @ mu])


def probes(t, XA, XB, reps=5):
    """Heads trained on brain B only, run on brain A after pullback; items are split 50/50 `reps` times."""
    tasks, (ri, steps) = labels()
    out = {}
    for name, (idx, y) in tasks.items():
        r = {k: [] for k in ("transplanted", "native_B", "raw_head_on_A", "native_A", "majority", "transplanted_auroc",
                             "raw_head_on_A_auroc", "native_B_auroc")}
        for s in range(reps):
            p = np.random.default_rng(s).permutation(len(idx))
            tr, te = p[: len(p) // 2], p[len(p) // 2:]
            hB, hA = train_probe(XB[idx[tr]], y[tr], s), train_probe(XA[idx[tr]], y[tr], s)
            acc = lambda h, X: float((predict(h, X[idx[te]]) == y[te]).mean())
            auc = lambda W, b: float(roc_auc_score(y[te], (XA[idx[te]] @ (W[1] - W[0]) + b[1] - b[0]).numpy()))
            r["transplanted_auroc"].append(auc(*t.pullback_linear_head(hB[0], hB[1])))
            r["raw_head_on_A_auroc"].append(auc(hB[0], hB[1]))
            r["native_B_auroc"].append(float(roc_auc_score(y[te], (XB[idx[te]] @ (hB[0][1] - hB[0][0])).numpy())))
            r["transplanted"].append(acc((*t.pullback_linear_head(hB[0], hB[1]), hB[2]), XA))
            r["native_B"].append(acc(hB, XB))
            r["native_A"].append(acc(hA, XA))
            r["majority"].append(float(max((y[te] == c).mean() for c in (0, 1))))
            r["raw_head_on_A"].append(acc(hB, XA))
        out[name] = {k: dict(mean=float(np.mean(v)), std=float(np.std(v))) for k, v in r.items() if v}
    r = {k: [] for k in ("transplanted", "native_B", "raw_head_on_A", "native_A")}
    for s in range(reps):
        p = np.random.default_rng(s).permutation(len(ri))
        tr, te = p[: len(p) // 2], p[len(p) // 2:]
        hB, hA = ridge_head(XB[ri[tr]], steps[tr]), ridge_head(XA[ri[tr]], steps[tr])
        rho = lambda W, b, X: float(spearmanr((X[ri[te]] @ W.T + b)[:, 0].numpy(), steps[te])[0])
        r["transplanted"].append(rho(*t.pullback_linear_head(*hB), XA))
        r["native_B"].append(rho(*hB, XB))
        r["raw_head_on_A"].append(rho(*hB, XA))
        r["native_A"].append(rho(*hA, XA))
    out["gsm8k_step_count_spearman"] = {k: dict(mean=float(np.mean(v)), std=float(np.std(v))) for k, v in r.items()}
    return out


def evaluate(cfg, method, idx, latency=False, probe=True):
    n = cfg["rownorm"]
    Xa, Ya = rownorm(feats(A, "wit", cfg["x_layer"]), n)[idx], rownorm(feats(B, "wit", cfg["y_layer"]), n)[idx]
    X, Y = stack(A, cfg["x_layer"], n), stack(B, cfg["y_layer"], n)
    ay = P.Anchors(Ya)
    if method == "identity":
        t = P.LinearTranslator()._set(torch.eye(Xa.shape[1], dtype=torch.float64), P.Anchors(Xa), ay)
    else:
        t = build(method, cfg["hp"]).fit(Xa, ay)
    Yh, score = t.translate(X), P.Scorer(ay, **(cfg["scorer"] or {}))
    S, N, h = score(Yh, Y), P.Scorer(ay)(Yh, Y), len(X) // 2
    rr = (1 / (P.retrieval_ranks(S) + 1) + 1 / (P.retrieval_ranks(S.T) + 1)) / 2
    out = dict(config=cfg, n_anchors=len(idx), n_test=len(X), retrieval=P.retrieval_metrics(S), mrr=mrr(S),
               mrr_native_cosine=mrr(N), mrr_ci=bootstrap_ci(rr), rr=rr.tolist(),
               gsm8k_only=P.retrieval_metrics(S[:h, :h]), arc_only=P.retrieval_metrics(S[h:, h:]),
               cosine_true_pair=float(N.diagonal().mean()),
               cosine_wrong_pair=float((N.sum() - N.diagonal().sum()) / (N.numel() - len(N))),
               relative_error=float((Yh - Y).norm() / (Y - Y.mean(0)).norm()))
    if latency:
        out["fit_ms"] = fit_latency_ms(lambda: build(method, cfg["hp"]), Xa, Ya)
    if probe:
        out["probes"] = probes(t, X, Y)
    return out


def depth_profile(cfg, idx):
    """Whitened method at every depth with the CV-chosen hyper-parameters frozen. Layer 0 is the static
    token embedding (a bag of words), so it shows what lexical overlap alone achieves. Descriptive only."""
    rows = []
    for a, b in ((0, 0), (3, 4), (6, 8), (12, 12), (15, 16), (18, 20), (21, 24), (24, 28)):
        r = evaluate({**cfg, "x_layer": a, "y_layer": b}, "whitened", idx)
        rows.append(dict(x_layer=a, y_layer=b, mrr=r["mrr"], x2y=r["retrieval"]["x2y"], y2x=r["retrieval"]["y2x"], probes=r["probes"]))
    return rows


def main():
    torch.set_num_threads(4)
    idx, folds = anchors()
    path = f"{ROOT}/results/exp2_config.json"
    best = json.load(open(path)) if "--reuse-config" in sys.argv else select(lambda l: feats(A, "wit", l), lambda l: feats(B, "wit", l), QWEN_LAYERS, DIFF_LAYERS, folds)
    json.dump(best, open(path, "w"), indent=1)
    res = {m: evaluate(best[m], m, idx, latency=True) for m in METHODS}
    res["ols"] = evaluate({**best["ridge"], "hp": dict(alpha=1e-8)}, "ols", idx)
    res["random"] = evaluate({**best["whitened"], "hp": dict(seed=0)}, "random", idx)
    res["identity"] = evaluate(best["whitened"], "identity", idx)
    d = lambda a, b: np.array(res[a]["rr"]) - np.array(res[b]["rr"])
    n = 800
    out = dict(methods=res, chance={"R@1": 1 / n, "R@5": 5 / n, "MRR": float((1 / np.arange(1, n + 1)).mean())},
               whitened_minus_ridge_mrr=dict(mean=float(d("whitened", "ridge").mean()), ci=bootstrap_ci(d("whitened", "ridge"))),
               whitened_minus_procrustes_mrr=dict(mean=float(d("whitened", "procrustes").mean()), ci=bootstrap_ci(d("whitened", "procrustes"))),
               all_1023_wikipedia_anchors={m: {k: v for k, v in evaluate(best[m], m, wit_items(), probe=False).items() if k != "rr"} for m in METHODS})
    out["depth_profile"] = depth_profile(best["whitened"], idx)
    json.dump(out, open(f"{ROOT}/results/exp2.json", "w"), indent=1)


if __name__ == "__main__":
    main()
