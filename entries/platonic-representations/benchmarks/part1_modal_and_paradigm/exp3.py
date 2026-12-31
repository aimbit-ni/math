# SPDX-License-Identifier: MIT
"""Experiment 3: anchor budgets, anchor choice, and the label-free certificate. Usage: exp3.py modal|paradigm

Layers, rank cap, shrinkage and scorer are the ones seen-topic CV chose in Experiments 1 and 2.
Every repetition draws a random 80 % of the anchor pool, so the deterministic pivoted-QR arm has a
spread too. All arms of one repetition share that draw, except `starved`, which samples one full topic.
"""
import json
import sys

import numpy as np
import torch
from joblib import Parallel, delayed
from scipy.stats import spearmanr
from sklearn.metrics import roc_auc_score

import platonic_v2 as P
from assets import load_wit
from common import ROOT, feats, load_topics, mrr, rownorm, wit_items

CAPTIONS = load_wit()[1]
BUDGETS, REPS = (16, 32, 64, 128, 256), 20
# largest_norm and longest_caption are trivial controls: does pivoted QR do more than pick big or long rows?
ARMS = ("starved", "random", "pivoted_qr", "pivoted_qr_lowrank", "largest_norm", "longest_caption")


def setting(name):
    """(X, Y, topic of each pool row, pool rows, unseen rows, config)."""
    y = load_topics()
    if name == "modal":
        cfg = json.load(open(f"{ROOT}/results/exp1_primary.json"))[0]["methods"]["whitened"]["config"]
        X, Y = feats("dino", "wit", tuple(cfg["x_layer"])), feats("qwen", "wit", cfg["y_layer"])
        keep = wit_items()
        pool, unseen = keep[~np.isin(y[keep], (2, 3))], keep[np.isin(y[keep], (2, 3))]
    else:
        cfg = json.load(open(f"{ROOT}/results/exp2_config.json"))["whitened"]
        g = lambda m, l: torch.cat([feats(m, c, l) for c in ("wit", "gsm8k", "arc")])
        X, Y = g("qwen", cfg["x_layer"]), g("diff", cfg["y_layer"])
        pool, unseen = wit_items(), np.arange(1024, 1824)
    return rownorm(X, cfg["rownorm"]), rownorm(Y, cfg["rownorm"]), y, pool, unseen, cfg


def choose(arm, m, sub, X, y, rng, pool):
    """Row ids of the anchors. The pivoted-QR arms read model A's features only."""
    if arm == "random":
        return rng.choice(sub, m, replace=False)
    if arm == "starved":
        # From the full pool: no single topic keeps 256 rows in an 80 % draw.
        ok = [t for t in range(5) if (y[pool] == t).sum() >= m]
        return rng.choice(pool[y[pool] == rng.choice(ok)], m, replace=False)
    if arm == "largest_norm":
        return sub[(X[sub] - X[sub].mean(0)).norm(dim=1).argsort(descending=True)[:m].numpy()]
    if arm == "longest_caption":
        return sub[np.argsort([-len(CAPTIONS[i]) for i in sub], kind="stable")[:m]]
    return sub[P.select_pivoted_qr_anchors(X[sub], m, rank=None if arm == "pivoted_qr" else m // 2)]


def certificate(t, X, Y, test, is_unseen):
    c = P.ood_certificate(X[test], t.ax, rank=t.rank)
    err = (t.translate(X[test]) - Y[test]).norm(dim=1).numpy()
    rel = err / (Y[test] - t.ay.mu).norm(dim=1).numpy()
    scores = {"kappa": c["kappa"], "rho_perp": c["rho_perp"],
              "input_norm_baseline": (X[test] - t.ax.mu).norm(dim=1).numpy()}
    out = {}
    for k, s in scores.items():
        out[k] = dict(spearman_error=float(spearmanr(s, err)[0]), spearman_relative_error=float(spearmanr(s, rel)[0]),
                      spearman_error_unseen_only=float(spearmanr(s[is_unseen], err[is_unseen])[0]),
                      auroc_top_quartile_error=float(roc_auc_score(err >= np.quantile(err, 0.75), s)),
                      auroc_unseen_vs_seen=float(roc_auc_score(is_unseen, s)))
    out["mean_error_seen"], out["mean_error_unseen"] = float(err[~is_unseen].mean()), float(err[is_unseen].mean())
    return out


def one(name, m, arm, rep):
    torch.set_num_threads(1)
    X, Y, y, pool, unseen, cfg = setting(name)
    rng = np.random.default_rng([rep, m])
    sub = np.sort(rng.choice(pool, int(0.8 * len(pool)), replace=False))
    a = choose(arm, m, sub, X, y, rng, pool)
    ax, ay = P.Anchors(X[a]), P.Anchors(Y[a])
    rel = lambda t, i: float((t.translate(X[i]) - Y[i]).norm() / (Y[i] - ay.mu).norm())
    out = dict(m=m, arm=arm, rep=rep)
    fits = {"saturated": P.SpectralWhitenedProcrustes(r=m - 1, shrink=0),
            "regularised": P.SpectralWhitenedProcrustes(r=min(m - 2, cfg["hp"]["r"]), shrink=cfg["hp"]["shrink"])}
    for k, t in fits.items():
        t.fit(ax, ay)
        S = P.Scorer(ay, **(cfg["scorer"] or {}))(t.translate(X[unseen]), Y[unseen])
        r = P.retrieval_metrics(S)
        out[k] = dict(anchor_error=rel(t, a), unseen_error=rel(t, unseen), mrr=mrr(S),
                      r1=(r["x2y"]["R@1"] + r["y2x"]["R@1"]) / 2)
    rest = np.setdiff1d(pool, a)
    test = np.r_[rest, unseen]
    out["certificate"] = certificate(fits["regularised"], X, Y, test, np.r_[np.zeros(len(rest), bool), np.ones(len(unseen), bool)])
    return out


def aggregate(rows):
    """Mean and std over repetitions of every numeric leaf."""
    if isinstance(rows[0], dict):
        return {k: aggregate([r[k] for r in rows]) for k in rows[0] if k not in ("m", "arm", "rep")}
    return dict(mean=float(np.mean(rows)), std=float(np.std(rows)))


if __name__ == "__main__":
    name = sys.argv[1]
    jobs = [(m, arm, rep) for m in BUDGETS for arm in ARMS for rep in range(REPS)]
    rows = Parallel(n_jobs=4)(delayed(one)(name, *j) for j in jobs)
    get = lambda m, arm: [r for r in rows if r["m"] == m and r["arm"] == arm]
    out = dict(table={str(m): {arm: aggregate(get(m, arm)) for arm in ARMS} for m in BUDGETS}, reps=REPS, paired={})
    for m in BUDGETS:           # paired by repetition: same pool for every arm
        base = np.array([r["regularised"]["mrr"] for r in get(m, "random")])
        out["paired"][str(m)] = {arm: dict(mrr_minus_random=float((np.array([r["regularised"]["mrr"] for r in get(m, arm)]) - base).mean()),
                                           wins=int((np.array([r["regularised"]["mrr"] for r in get(m, arm)]) > base).sum()))
                                 for arm in ARMS if arm != "random"}
    json.dump(out, open(f"{ROOT}/results/exp3_{name}.json", "w"), indent=1)
