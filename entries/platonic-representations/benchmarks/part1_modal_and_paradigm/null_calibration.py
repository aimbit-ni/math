# SPDX-License-Identifier: MIT
"""Null-calibrated CKA and mutual kNN between all DINOv2 and Qwen3.5 layers on wit_1024.

The null distribution shuffles the pairing and takes the maximum over all layer pairs, following Groeger,
Wen and Brbic (arXiv 2602.14486). All 1,024 pairs enter, including the one duplicate caption.
Usage: null_calibration.py
"""
import json
import math

import numpy as np
import torch

import platonic_v2 as P
from common import DINO_LAYERS, QWEN_LAYERS, ROOT, feats

nz = torch.nn.functional.normalize


def calibrated_grid(n_perm=200, alpha=0.05):
    """Best-layer score calibrated as an aggregate: one permutation is shared by all layers of model B."""
    X = [nz(feats("dino", "wit", l), dim=1) for l in DINO_LAYERS]
    Y = [nz(feats("qwen", "wit", l), dim=1) for l in QWEN_LAYERS]
    out, n = {}, len(X[0])
    for metric in ("cka", "mutual_knn"):
        if metric == "cka":
            u, scale = (lambda F: (lambda K: (K / K.norm()).float())(P.center_gram(F @ F.T))), 1.0
        else:
            u, scale = (lambda F: P._knn_mask(F @ F.T, 10).float()), n * 10
        A, B = torch.stack([u(F).flatten() for F in X]), torch.stack([u(F) for F in Y])
        f = lambda T: (A @ T.flatten(1).T / scale).numpy()
        S, g = f(B), torch.Generator().manual_seed(0)
        null = np.stack([f(B[:, p][:, :, p]) for p in (torch.randperm(n, generator=g) for _ in range(n_perm))])
        T, Tn = S.max(), null.max((1, 2))
        tau = np.sort(np.append(Tn, T))[math.ceil((1 - alpha) * (n_perm + 1)) - 1]
        i, j = np.unravel_index(S.argmax(), S.shape)
        out[metric] = dict(best_pair=[DINO_LAYERS[i], QWEN_LAYERS[j]], raw=float(T), null_mean=float(Tn.mean()),
                           tau=float(tau), calibrated=float(max((T - tau) / (1 - tau), 0)),
                           p=float((1 + (Tn >= T).sum()) / (n_perm + 1)), grid_min=float(S.min()))
    return out


if __name__ == "__main__":
    torch.set_num_threads(4)
    json.dump(calibrated_grid(), open(f"{ROOT}/results/null_calibration.json", "w"), indent=1)
