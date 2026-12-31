# SPDX-License-Identifier: MIT
"""Shared data access, split logic and model selection. Nothing here looks at a held-out topic."""
import functools
import itertools
import json
import os
import time

import numpy as np
import torch
from joblib import Parallel, delayed

import platonic_v2 as P
from topics import TOPICS, load_topics

ROOT = os.path.dirname(os.path.abspath(__file__))
for _d in ("cache", "results"):
    os.makedirs(f"{ROOT}/{_d}", exist_ok=True)
DINO_LAYERS = [(p, l) for p in ("cls", "patch") for l in (6, 8, 10, 11, 12)]
QWEN_LAYERS = (6, 9, 12, 15, 18, 21, 24)
DIFF_LAYERS = (4, 8, 12, 16, 20, 24, 28)
METHODS = ("ridge", "procrustes", "whitened")
METHOD_NAMES = {"random": "Random orthogonal", "identity": "Unaligned (identity)", "ols": "Ordinary least squares",
                "ridge": "Ridge (CV)", "procrustes": "Subspace Procrustes, unwhitened (CV)",
                "whitened": "Spectral-Whitened Procrustes (CV)", "filtered": "Filtered Whitened Procrustes (CV)"}
_cache = {}


def feats(model, corpus, layer):
    """float64 features of one layer; `layer` is an int, or (pooling, int) for DINOv2."""
    key = (model, corpus)
    if key not in _cache:
        _cache[key] = torch.load(f"{ROOT}/cache/{model}_{corpus}.pt", mmap=True)
    d = _cache[key]
    F = d[layer[0]][:, layer[1]] if model == "dino" else d["mean"][:, layer]
    return F.to(torch.float64)


def rownorm(X, on):
    return torch.nn.functional.normalize(X, dim=1) if on else X


def wit_items():
    """Row ids of wit_1024 with the one exact duplicate caption removed (it has two right answers)."""
    from assets import load_wit

    path = f"{ROOT}/cache/wit_keep.json"
    if not os.path.exists(path):
        cap, seen, keep = load_wit()[1], set(), []
        for i, c in enumerate(cap):
            if c not in seen:
                seen.add(c)
                keep.append(i)
        json.dump(keep, open(path, "w"))
    return np.array(json.load(open(path)))


# ------------------------------------------------------------------ model selection
# The shrink grid first ended at 1.0. Seen-topic CV of the primary split chose that edge, so the grid
# was extended to 10 once and everything was rerun. All reported numbers come from the second run.
HYPER = {
    "ridge": [dict(alpha=a) for a in (0.03, 0.1, 0.3, 1, 3, 10, 30)],
    "procrustes": [dict(r=r) for r in (16, 32, 64, 128, 256)],
    "whitened": [dict(r=r, shrink=s) for r in (32, 64, 128, 256) for s in (0.01, 0.1, 0.3, 1.0, 3.0, 10.0)],
    # v2.1. r = 1024 means full rank, so ridge (power 1, floor 0) is inside this grid.
    "filtered": [dict(r=r, shrink_x=sx, shrink_y=sy, power=p, floor=f) for r in (64, 128, 256, 1024)
                 for sx in (0.3, 1.0, 3.0, 10.0, 30.0) for sy in (0.1, 1.0, 10.0, 100.0)
                 for p in (0.0, 0.5, 1.0, 1.5, 2.0) for f in (0.0, 0.05, 0.10)],
}
DEFAULT = {"filtered": dict(r=256, shrink_x=10.0, shrink_y=10.0, power=1.0, floor=0.0),
           "ridge": dict(alpha=1), "procrustes": dict(r=64), "whitened": dict(r=128, shrink=1.0)}
SCORERS = [None] + [dict(r=r, shrink=s) for r in (64, 256) for s in (0.1, 1.0)]
DEFAULT_SCORER = dict(r=128, shrink=0.1)


def build(method, hp):
    return {"ridge": P.RidgeTranslator, "ols": P.RidgeTranslator, "procrustes": P.SubspaceProcrustes,
            "whitened": P.SpectralWhitenedProcrustes, "filtered": P.FilteredWhitenedProcrustes, "random": P.RandomOrthogonal}[method](**hp)


def mrr(S):
    m = P.retrieval_metrics(S)
    return (m["x2y"]["MRR"] + m["y2x"]["MRR"]) / 2


def _cv_fold(getx, gety, xl, yl, norm, fit, val, jobs):
    """Mean of both retrieval directions' MRR on one inner fold for a list of (x_layer, y_layer, method, hp, scorer)."""
    torch.set_num_threads(1)
    ax = {l: P.Anchors(rownorm(getx(l), norm)[fit]) for l in xl}
    ay = {l: P.Anchors(rownorm(gety(l), norm)[fit]) for l in yl}
    vx = {l: rownorm(getx(l), norm)[val] for l in xl}
    vy = {l: rownorm(gety(l), norm)[val] for l in yl}
    out, last, yh, fkey, fac, sims, targets = [], None, None, None, None, {}, {}
    for i, j, method, hp, sc in jobs:
        if method == "filtered":
            # yhat - mu = Z diag(gamma) L^T, so all filters share one SVD, and cosines are taken in the r-dimensional
            # mode space. Same numbers as build().fit().translate() followed by Scorer (tested).
            k, s = (i, j, hp["r"], hp["shrink_x"], hp["shrink_y"]), json.dumps(sc)
            if k != fkey:
                L, R, rho = P.canonical_factors(ax[i], ay[j], *k[2:])
                fkey, fac, sims = k, ((vx[i] - ax[i].mu) @ R, L, rho), {}
            if (j, s) not in targets:
                f = P.Scorer(ay[j], **(sc or {}))
                targets[j, s] = f.P, torch.nn.functional.normalize((vy[j] - f.mu) if f.P is None else (vy[j] - f.mu) @ f.P, dim=1)
            if s not in sims:
                proj, T = targets[j, s]
                A = fac[1].T if proj is None else fac[1].T @ proj
                sims[s] = A @ T.T, A @ A.T
            Z = fac[0] * P.mode_filter(fac[2], hp["power"], hp["floor"])
            norm = ((Z @ sims[s][1]) * Z).sum(1, keepdim=True).clamp_min(0).sqrt().clamp_min(1e-12)
            out.append(mrr(Z @ sims[s][0] / norm))
            continue
        key = (i, j, method, json.dumps(hp))
        if key != last:
            yh, last = build(method, hp).fit(ax[i], ay[j]).translate(vx[i]), key
        out.append(mrr(P.Scorer(ay[j], **(sc or {}))(yh, vy[j])))
    return out


def select(getx, gety, xlayers, ylayers, folds, methods=METHODS, n_jobs=4, top=3, detail=None):
    """Two-stage search per method, scored on `folds` = [(fit_idx, val_idx)] of seen data only.

    Stage 1: all layer pairs, both row-norm settings, default hyper-parameters.
    Stage 2: full hyper-parameter and scorer grid on the best `top` pairs.
    Every method gets the same pairs, folds, scorers and budget rule. If `detail` is a dict it receives
    all stage-2 rows per method as (cv_mrr, hp).
    """
    pairs = list(itertools.product(xlayers, ylayers))

    def run(jobs_by_norm):
        tasks = [(n, f) for n in jobs_by_norm for f in range(len(folds))]
        res = Parallel(n_jobs=n_jobs)(delayed(_cv_fold)(
            getx, gety, sorted({j[0] for j in jobs_by_norm[n]}), sorted({j[1] for j in jobs_by_norm[n]}),
            n, *folds[f], jobs_by_norm[n]) for n, f in tasks)
        return {n: np.mean([r for (m, _), r in zip(tasks, res) if m == n], axis=0) for n in jobs_by_norm}

    s1_jobs = [(i, j, m, DEFAULT[m], DEFAULT_SCORER) for m in methods for i, j in pairs]
    s1 = run({False: s1_jobs, True: s1_jobs})
    s2_jobs = {False: [], True: []}
    for m in methods:
        cand = sorted(((s1[n][k], n, s1_jobs[k]) for n in s1 for k in range(len(s1_jobs)) if s1_jobs[k][2] == m),
                      key=lambda t: -t[0])[:top]
        for _, n, (i, j, *_r) in cand:
            s2_jobs[n] += [(i, j, m, hp, sc) for hp in HYPER[m] for sc in SCORERS]
    s2_jobs = {n: j for n, j in s2_jobs.items() if j}
    s2 = run(s2_jobs)
    best = {}
    for m in methods:
        if detail is not None:
            detail[m] = [(float(s2[n][k]), j[3]) for n in s2 for k, j in enumerate(s2_jobs[n]) if j[2] == m]
        sc, n, job = max(((s2[n][k], n, j) for n in s2 for k, j in enumerate(s2_jobs[n]) if j[2] == m), key=lambda t: t[0])
        best[m] = dict(x_layer=job[0], y_layer=job[1], rownorm=n, hp=job[3], scorer=job[4], cv_mrr=float(sc))
    return best


# ------------------------------------------------------------------ statistics, probes, timing
def bootstrap_ci(values, n=2000, seed=0):
    v = np.asarray(values, float)
    b = v[np.random.default_rng(seed).integers(0, len(v), (n, len(v)))].mean(1)
    return [float(np.quantile(b, 0.025)), float(np.quantile(b, 0.975))]


def fit_latency_ms(make, X, Y, reps=15):
    """Wall-clock of a complete fit from raw anchor matrices (means, both spectra, rotation, W_eff)."""
    t = []
    for _ in range(reps):
        s = time.perf_counter()
        make().fit(X, Y)
        t.append((time.perf_counter() - s) * 1e3)
    return dict(min=min(t), median=float(np.median(t)))


@functools.lru_cache(maxsize=8)
def _item_weights(strata, n, seed):
    """Bootstrap counts per item, drawn within strata; row 0 is all ones and gives the point estimate."""
    strata, rng = np.array(strata), np.random.default_rng(seed)
    w = np.ones((n + 1, len(strata)))
    for s in np.unique(strata):
        k = np.flatnonzero(strata == s)
        w[1:, k] = rng.multinomial(len(k), np.full(len(k), 1 / len(k)), size=n)
    return w


def cluster_ci(tables, n=2000, seed=0):
    """Mean over splits and its 95 % CI, resampling the underlying items.

    `tables`: one (item ids, values, class per item or None) per split. The same item sits in several
    splits, so one draw of item weights is used for all of them. With classes, a split's statistic is the
    macro average over its classes and items are drawn within classes.
    """
    ids = np.unique(np.concatenate([t[0] for t in tables]))
    pos = {i: k for k, i in enumerate(ids)}
    strata = np.zeros(len(ids), int)
    for i, _, c in tables:
        if c is not None:
            strata[[pos[k] for k in i]] = c
    w = _item_weights(tuple(strata.tolist()), n, seed)
    num, den, share = [], [], []                             # one column per (split, class)
    for i, v, c in tables:
        p, v, c = np.array([pos[k] for k in i]), np.asarray(v, float), np.zeros(len(i), int) if c is None else np.asarray(c)
        for g in np.unique(c):
            x, o = np.zeros(len(ids)), np.zeros(len(ids))
            x[p[c == g]], o[p[c == g]] = v[c == g], 1
            num.append(x), den.append(o), share.append(1 / len(np.unique(c)) / len(tables))
    stat = (w @ np.array(num).T / np.maximum(w @ np.array(den).T, 1e-12)) @ np.array(share)
    return dict(mean=float(stat[0]), ci=[float(np.quantile(stat[1:], q)) for q in (0.025, 0.975)])


def train_probe(X, y, seed=0, balanced=False):
    """Multinomial logistic probe with C chosen by CV on its own training data; returned in native coordinates.
    `balanced`: classes weigh the same in the loss, and C is chosen by balanced accuracy."""
    from sklearn.linear_model import LogisticRegression
    from sklearn.model_selection import StratifiedKFold, cross_val_score

    X, y = np.asarray(X), np.asarray(y)
    mu, sd = X.mean(0), X.std(0) + 1e-6
    Z = (X - mu) / sd
    cv = StratifiedKFold(3, shuffle=True, random_state=seed)
    kw = dict(class_weight="balanced") if balanced else {}
    C = max((1e-4, 1e-3, 1e-2, 1e-1), key=lambda c: cross_val_score(LogisticRegression(C=c, max_iter=300, **kw), Z, y, cv=cv,
                                                                    scoring="balanced_accuracy" if balanced else None).mean())
    clf = LogisticRegression(C=C, max_iter=1000, **kw).fit(Z, y)
    W, b = clf.coef_ / sd, clf.intercept_ - clf.coef_ @ (mu / sd)
    if len(clf.classes_) == 2:
        W, b = np.stack([-W[0], W[0]]) / 2, np.array([-b[0], b[0]]) / 2
    return torch.as_tensor(W), torch.as_tensor(b), clf.classes_


def predict(head, X, restrict=None):
    W, b, classes = head
    L = torch.as_tensor(X, dtype=torch.float64) @ W.T + b
    if restrict is not None:
        L[:, [i for i, c in enumerate(classes) if c not in restrict]] = -np.inf
    return classes[L.argmax(1).numpy()]
