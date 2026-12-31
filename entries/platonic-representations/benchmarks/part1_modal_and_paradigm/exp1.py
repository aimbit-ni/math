# SPDX-License-Identifier: MIT
"""Experiment 1: DINOv2 (never saw text) -> Qwen3.5 on topics the translator never saw.

Usage: exp1.py primary | rest 0 | rest 1 | rest 2 | ablation
"""
import json
import sys

import numpy as np
import torch

import platonic_v2 as P
from common import (DINO_LAYERS, METHODS, QWEN_LAYERS, ROOT, TOPICS, bootstrap_ci, build, feats, fit_latency_ms,
                    load_topics, mrr, predict, rownorm, select, train_probe, wit_items)
from topics import HELD_OUT, PRIMARY

getx, gety = (lambda l: feats("dino", "wit", l)), (lambda l: feats("qwen", "wit", l))


def split(held):
    keep, y = wit_items(), load_topics()
    seen, unseen = keep[~np.isin(y[keep], held)], keep[np.isin(y[keep], held)]
    folds = [(seen[y[seen] != t], seen[y[seen] == t]) for t in sorted(set(y[seen]))]
    return y, seen, unseen, folds


def evaluate(cfg, method, seen, unseen, y, held, probe=True, latency=False):
    X, Y = rownorm(getx(cfg["x_layer"]), cfg["rownorm"]), rownorm(gety(cfg["y_layer"]), cfg["rownorm"])
    ay = P.Anchors(Y[seen])
    t = build(method, cfg["hp"]).fit(X[seen], ay)
    Yh = t.translate(X[unseen])
    S = P.Scorer(ay, **(cfg["scorer"] or {}))(Yh, Y[unseen])
    N = P.Scorer(ay)(Yh, Y[unseen])
    rr = {"x2y": 1 / (P.retrieval_ranks(S) + 1), "y2x": 1 / (P.retrieval_ranks(S.T) + 1)}
    out = dict(config=cfg, n_test=len(unseen), n_anchors=len(seen), retrieval=P.retrieval_metrics(S), mrr=mrr(S),
               mrr_native_cosine=mrr(N), mrr_ci=bootstrap_ci((rr["x2y"] + rr["y2x"]) / 2),
               rr=((rr["x2y"] + rr["y2x"]) / 2).tolist(),
               cosine_true_pair=float(N.diagonal().mean()),
               cosine_wrong_pair=float((N.sum() - N.diagonal().sum()) / (N.numel() - len(N))))
    if latency:
        out["fit_ms"] = fit_latency_ms(lambda: build(method, cfg["hp"]), X[seen], Y[seen])
    if probe:
        out["skill"] = skill(t, X, Y, seen, unseen, y, held)
    return out


def skill(t, X, Y, seen, unseen, y, held):
    """Topic classifier trained on captions only, pulled back to DINOv2 space, tested on photographs.

    Cross-fit: captions of one half of the unseen-topic items train the probe, photographs of the
    other half test it, so the probe never sees the caption that belongs to a test photograph.
    """
    order = np.random.default_rng(0).permutation(unseen)
    halves = [np.sort(order[::2]), np.sort(order[1::2])]
    acc = {k: [] for k in ("image_5way", "image_unseen_only", "text_5way", "text_unseen_only", "pullback_gap")}
    for a, b in (halves, halves[::-1]):
        tr = np.concatenate([seen, a])
        W, bias, cl = train_probe(Y[tr], y[tr])
        WA, bA = t.pullback_linear_head(W, bias)
        A, B = (WA, bA, cl), (W, bias, cl)
        acc["pullback_gap"].append(float((X[b] @ WA.T + bA - (t.translate(X[b]) @ W.T + bias)).abs().max()))
        acc["image_5way"] += list(predict(A, X[b]) == y[b])
        acc["image_unseen_only"] += list(predict(A, X[b], held) == y[b])
        acc["text_5way"] += list(predict(B, Y[b]) == y[b])
        acc["text_unseen_only"] += list(predict(B, Y[b], held) == y[b])
    gap = max(acc.pop("pullback_gap"))
    r = {k: float(np.mean(v)) for k, v in acc.items()}
    r["image_5way_ci"], r["image_unseen_only_ci"] = bootstrap_ci(acc["image_5way"]), bootstrap_ci(acc["image_unseen_only"])
    r["max_pullback_logit_gap"] = gap
    return r


def references(cfg, seen, unseen, y, held):
    """Chance level and the supervised ceiling: a probe trained on labelled photographs."""
    X = getx(cfg["x_layer"])
    order = np.random.default_rng(0).permutation(unseen)
    halves = [np.sort(order[::2]), np.sort(order[1::2])]
    sup5, sup2 = [], []
    for a, b in (halves, halves[::-1]):
        tr = np.concatenate([seen, a])
        h = train_probe(X[tr], y[tr])
        sup5 += list(predict(h, X[b]) == y[b])
        sup2 += list(predict(h, X[b], held) == y[b])
    n = len(unseen)
    return dict(chance={"R@1": 1 / n, "R@5": 5 / n, "R@10": 10 / n, "MRR": float((1 / np.arange(1, n + 1)).mean())},
                majority_unseen_only=float(max(np.mean(y[unseen] == h) for h in held)),
                supervised_image_probe_5way=float(np.mean(sup5)), supervised_image_probe_unseen_only=float(np.mean(sup2)))


def run_split(held, latency=False, n_jobs=4):
    torch.set_num_threads(4)
    y, seen, unseen, folds = split(held)
    assert not set(y[seen]) & set(y[unseen]) and not set(seen) & set(unseen)
    best = select(getx, gety, DINO_LAYERS, QWEN_LAYERS, folds, n_jobs=n_jobs)
    out = dict(held_out=[TOPICS[h] for h in held], anchor_topics=[TOPICS[t] for t in sorted(set(y[seen]))],
               n_seen=len(seen), n_unseen=len(unseen), methods={})
    for m in METHODS:
        out["methods"][m] = evaluate(best[m], m, seen, unseen, y, held, latency=latency)
    ref = best["whitened"]
    out["methods"]["ols"] = evaluate({**best["ridge"], "hp": dict(alpha=1e-8)}, "ols", seen, unseen, y, held)
    rnd = [evaluate({**ref, "hp": dict(seed=s)}, "random", seen, unseen, y, held) for s in range(5)]
    out["methods"]["random"] = {**rnd[0], "mrr_over_5_seeds": [r["mrr"] for r in rnd],
                                "image_5way_over_5_seeds": [r["skill"]["image_5way"] for r in rnd],
                                "image_unseen_only_over_5_seeds": [r["skill"]["image_unseen_only"] for r in rnd]}
    out["references"] = references(ref, seen, unseen, y, held)
    d = np.array(out["methods"]["whitened"]["rr"]) - np.array(out["methods"]["ridge"]["rr"])
    out["whitened_minus_ridge_mrr"] = dict(mean=float(d.mean()), ci=bootstrap_ci(d))
    return out


def shrink_ablation():
    """Whitened method on the primary split, everything frozen except the shrinkage. shrink -> infinity
    removes the whitening, so the curve shows whether whitening itself helps. Descriptive only."""
    cfg = json.load(open(f"{ROOT}/results/exp1_primary.json"))[0]["methods"]["whitened"]["config"]
    cfg["x_layer"] = tuple(cfg["x_layer"])
    y, seen, unseen, folds = split(PRIMARY)
    rows = []
    for s in (0.001, 0.01, 0.1, 0.3, 1, 3, 10, 100, 1000):
        c = {**cfg, "hp": dict(r=cfg["hp"]["r"], shrink=s)}
        ev = lambda f, v: evaluate(c, "whitened", f, v, y, PRIMARY, probe=False)["mrr"]
        r = evaluate(c, "whitened", seen, unseen, y, PRIMARY)
        rows.append(dict(shrink=s, seen_cv_mrr=float(np.mean([ev(*f) for f in folds])), unseen_mrr=r["mrr"],
                         image_unseen_only=r["skill"]["image_unseen_only"]))
    return rows


if __name__ == "__main__":
    if sys.argv[1] == "ablation":
        torch.set_num_threads(4)
        json.dump(shrink_ablation(), open(f"{ROOT}/results/exp1_ablation.json", "w"), indent=1)
        sys.exit()
    splits = [PRIMARY] if sys.argv[1] == "primary" else HELD_OUT[1:]
    if len(sys.argv) > 2:
        splits = splits[int(sys.argv[2])::3]
    res = [run_split(h, latency=sys.argv[1] == "primary", n_jobs=4) for h in splits]
    json.dump(res, open(f"{ROOT}/results/exp1_{'_'.join(sys.argv[1:])}.json", "w"), indent=1)
