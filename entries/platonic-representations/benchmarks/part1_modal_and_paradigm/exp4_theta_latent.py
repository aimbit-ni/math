# SPDX-License-Identifier: MIT
"""Experiment 4, v2.1: weights -> compact latent -> reconstructed weights, on MLPs over real Qwen3.5 features.

24 networks 1024 -> h -> 7 per setting. Each has its own seed and its own random 80 % of the training rows.
Four folds of 6: every network is held out once, the PCA basis comes from the other 18. "Canonical" permutes
the hidden neurons of every network to match a reference checkpoint (the first of the 18) before the PCA.

k = 0 is the mean of the 18 training networks and carries nothing about the held-out one. It is the control
that decides whether the latent code itself does anything.
"""
import json

import numpy as np
import torch
from joblib import Parallel, delayed

import platonic_v2 as P
from common import ROOT, bootstrap_ci
from exp4 import ACTS, LAYER, corpus, split, train_mlp

M, FOLDS, KS = 24, 4, (0, 1, 2, 4, 8, 12, 17)


def data():
    X, y = corpus("qwen", LAYER)
    tr, te = split(y)
    X = (X - X[tr].mean(0)) / X[tr].std(0)
    return X[tr], torch.as_tensor(y[tr]), X[te], torch.as_tensor(y[te])


def member(act, h, i):
    torch.set_num_threads(1)
    X, y, _, _ = data()
    sub = np.random.default_rng(i).permutation(len(X))[: int(0.8 * len(X))]
    return train_mlp(X[sub].float(), y[sub], act, 1000 + i, h)


def latent_basis(T, nets, train, X_align, canonical):
    """(all networks in the chosen gauge, PCA fitted on the `train` ones only)."""
    nets = [T.canonicalize(nets[train[0]], p, X_align) for p in nets] if canonical else nets
    return nets, P.WeightLatent().fit([nets[i] for i in train])


def fidelity(T, p, q, X, y):
    """Test accuracy and loss of q, and how closely q reproduces the outputs of p."""
    A, B = T.forward(p, X), T.forward(q, X)
    la, lb = A.log_softmax(1), B.log_softmax(1)
    return dict(acc=float((B.argmax(1) == y).double().mean()), loss=float(torch.nn.functional.cross_entropy(B, y)),
                kl=float((la.exp() * (la - lb)).sum(1).mean()), agreement=float((A.argmax(1) == B.argmax(1)).double().mean()),
                logit_error=float((A - B).norm() / (A - A.mean(0)).norm()))


def study(act, h):
    nets = Parallel(n_jobs=4)(delayed(member)(act, h, i) for i in range(M))
    T, (Xtr, _, X, y) = P.ThetaCanonicalizer(ACTS[act]), data()
    rows = {g: {k: [] for k in KS} for g in ("raw", "canonical")}
    train_var, single, other, near = {g: [] for g in rows}, [], [], []
    for f in range(FOLDS):
        test = list(range(f, M, FOLDS))
        train = [i for i in range(M) if i not in test]
        for g in rows:
            N, L = latent_basis(T, nets, train, Xtr, g == "canonical")
            cum = (L.S ** 2).cumsum(0) / (L.S ** 2).sum()
            train_var[g].append([0.0 if k == 0 else float(cum[min(k, len(cum)) - 1]) for k in KS])
            for i in test:
                v = L.flatten(N[i])
                for k in KS:
                    q = L.decode(L.encode(N[i], k), N[i])
                    e = float((L.flatten(q) - v).norm() ** 2 / (v - L.mu).norm() ** 2)
                    rows[g][k].append(dict(model=i, var_explained=1 - e, **fidelity(T, N[i], q, X, y)))
                if g == "canonical":
                    single.append(dict(model=i, **fidelity(T, nets[i], N[i], X, y)))    # same function: KL = 0
                    d = [float((L.flatten(N[j]) - v).norm()) for j in train]
                    near.append(dict(model=i, **fidelity(T, N[i], N[train[int(np.argmin(d))]], X, y)))
                    o = [fidelity(T, N[i], N[j], X, y) for j in train]
                    other.append(dict(model=i, **{m: float(np.mean([r[m] for r in o])) for m in o[0]}))
    agg = lambda R: {m: dict(mean=float(np.mean([r[m] for r in R])), std=float(np.std([r[m] for r in R]))) for m in R[0] if m != "model"}
    pair = lambda A, B, m: (lambda d: dict(mean=float(np.mean(d)), ci=bootstrap_ci(d)))([a[m] - b[m] for a, b in zip(A, B)])
    n = P.WeightLatent.flatten(nets[0]).numel()
    return dict(
        original=agg(single), other_checkpoint=agg(other), nearest_checkpoint=agg(near), n_parameters=n,
        latent={g: {str(k): dict(**agg(rows[g][k]), train_var_explained=float(np.mean([v[KS.index(k)] for v in train_var[g]])),
                                 minus_mean_network={m: pair(rows[g][k], rows[g][0], m) for m in ("acc", "kl")},
                                 minus_original_acc=pair(rows[g][k], single, "acc")) for k in KS} for g in rows},
        canonical_minus_raw={str(k): {m: pair(rows["canonical"][k], rows["raw"][k], m) for m in ("acc", "loss", "kl")} for k in KS},
        storage_ratio_24_models={str(k): 24 * n / ((k + 1) * n + 24 * k) for k in KS})


if __name__ == "__main__":
    out = dict(models=M, folds=FOLDS, layer=LAYER, settings={f"{a}_{h}": study(a, h) for h in (8, 16) for a in ACTS})
    json.dump(out, open(f"{ROOT}/results/exp4_theta_latent.json", "w"), indent=1)
