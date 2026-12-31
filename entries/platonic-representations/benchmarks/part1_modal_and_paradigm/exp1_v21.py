# SPDX-License-Identifier: MIT
"""Experiment 1, v2.1: filtered canonical modes and open-world classification. Usage: exp1_v21.py 0 | 1 | 2 | ar | summary

Two protocols per two-topic hold-out.
  A  "v2.0 anchors": every seen-topic pair is an anchor, tests are the unseen-topic photographs. The v2.0
     configurations are reused, so v2.0 numbers must come out again (asserted).
  B  "open world": 20 % of the seen-topic pairs are set aside first. They enter neither model selection, nor
     the translator, nor the amplitude ratio, nor the text classifier. The test is a mixture of photographs
     from all five topics; the score is the mean of the five class accuracies (chance 20 %).

Fixed before any result was computed: the primary variant is `filtered` with head `balanced_amp`.
"""
import json
import sys

import numpy as np
import torch

import exp1
import platonic_v2 as P
from common import (DINO_LAYERS, METHODS, QWEN_LAYERS, ROOT, TOPICS, bootstrap_ci, build, cluster_ci, load_topics, predict, rownorm,
                    select, train_probe)
from topics import HELD_OUT

ALL = METHODS + ("filtered",)
SINGLE = ("v20", "balanced", "amp", "balanced_amp", "prototype")      # one photograph at a time, affine pullback
BATCH = ("batch_mean", "sinkhorn")                                      # transductive: need an unlabelled test batch


def carve(seen, y, frac=0.2, seed=0):
    """(anchors, held-out seen rows, leave-one-topic-out folds inside the anchors), stratified by topic."""
    rng = np.random.default_rng(seed)
    test = np.sort(np.concatenate([rng.permutation(seen[y[seen] == t])[: round(frac * (y[seen] == t).sum())] for t in np.unique(y[seen])]))
    fit = np.setdiff1d(seen, test)
    return fit, test, [(fit[y[fit] != t], fit[y[fit] == t]) for t in np.unique(y[fit])]


def heads(t, Y, tr, y):
    """Classifiers on captions `tr`, pulled back to photograph space. No photograph of any kind is read here."""
    s = t.rescaled(t.anchor_amplitude_ratio())
    plain, bal = train_probe(Y[tr], y[tr]), train_probe(Y[tr], y[tr], balanced=True)
    proto = P.cosine_prototype_head(Y[tr], y[tr], t.ay.mu)
    pull = lambda m, h: (*m.pullback_linear_head(h[0], h[1]), h[2])
    return dict(v20=pull(t, plain), balanced=pull(t, bal), amp=pull(s, plain), balanced_amp=pull(s, bal), prototype=pull(t, proto)), (s, bal, plain)


def transductive(s, bal, X_batch, target_mean):
    """Class scores of one unlabelled batch; both rules assume that the batch holds the five classes equally often."""
    Yh, (W, b, cl) = s.translate(X_batch), bal
    return dict(batch_mean=(Yh - Yh.mean(0) + target_mean) @ W.T + b, sinkhorn=P.sinkhorn_prior(Yh @ W.T + b)), cl


def classify(t, X, Y, anchors, seen_test, unseen, y, held):
    """Per-item correctness. Captions of one half of the unseen items train, photographs of the other half test."""
    order = np.random.default_rng(0).permutation(unseen)
    halves = [np.sort(order[::2]), np.sort(order[1::2])]
    names = SINGLE + BATCH
    u5, u2, s5 = ({k: {} for k in names} for _ in range(3))
    text, gap, prior = {}, 0.0, []
    for a, b in (halves, halves[::-1]):
        tr = np.concatenate([anchors, a])
        H, (s, bal, plain) = heads(t, Y, tr, y)
        mix = np.concatenate([b, seen_test])
        top = lambda L, cl, keep=None: cl[(L if keep is None else L.masked_fill(~torch.as_tensor(np.isin(cl, keep)), -np.inf)).argmax(1).numpy()]
        for k in SINGLE:
            W, bias, cl = H[k]
            L = X[mix] @ W.T + bias
            ok5, ok2 = top(L, cl) == y[mix], top(L[:len(b)], cl, held) == y[b]
            u5[k].update(zip(b, ok5)), u2[k].update(zip(b, ok2))
            for i, v in zip(seen_test, ok5[len(b):]):
                s5[k].setdefault(i, []).append(v)
        target = torch.stack([Y[tr][y[tr] == c].mean(0) for c in np.unique(y[tr])]).mean(0)
        (Lu, cl), (Lm, _) = transductive(s, bal, X[b], target), transductive(s, bal, X[mix], target)
        for k in BATCH:                                      # `u5` here: the batch holds unseen topics only
            u5[k].update(zip(b, top(Lu[k], cl) == y[b])), u2[k].update(zip(b, top(Lu[k], cl, held) == y[b]))
            for i, v in zip(mix, top(Lm[k], cl) == y[mix]):
                s5[k].setdefault(i, []).append(v)
        text.update(zip(b, predict(bal, Y[b]) == y[b]))
        gap = max(gap, float((X[b] @ H["balanced_amp"][0].T + H["balanced_amp"][1] - (s.translate(X[b]) @ bal[0].T + bal[1])).abs().max()))
        # Where does an uninformative photograph land? Logits at the anchor mean, best seen minus best unseen class.
        for h in (plain, bal):
            L, un = t.ay.mu @ h[0].T + h[1], np.isin(h[2], held)
            prior.append(float(L[~un].max() - L[un].max()))
    out = {}
    for k in names:
        mixed = {i: float(np.mean(v)) for i, v in s5[k].items()}
        if k in SINGLE:
            mixed.update({i: float(v) for i, v in u5[k].items()})
        items = {}
        if len(seen_test):
            ids = np.array(sorted(mixed))
            v = np.array([mixed[i] for i in ids])
            acc = {int(c): float(v[y[ids] == c].mean()) for c in np.unique(y[ids])}
            su, ss = np.mean([acc[c] for c in held]), np.mean([a for c, a in acc.items() if c not in held])
            items = dict(macro5=float(np.mean(list(acc.values()))), macro5_ci=macro_ci(v, y[ids]), seen_macro=float(ss), unseen_macro=float(su),
                         harmonic=float(2 * su * ss / (su + ss)) if su + ss else 0.0, per_class={TOPICS[c]: a for c, a in acc.items()},
                         items_mix=[ids.tolist(), v.tolist()])
        ids = sorted(u5[k])
        v5, v2 = [float(u5[k][i]) for i in ids], [float(u2[k][i]) for i in ids]
        out[k] = dict(image_5way=float(np.mean(v5)), image_5way_ci=bootstrap_ci(v5), image_unseen_only=float(np.mean(v2)),
                      image_unseen_only_ci=bootstrap_ci(v2), unseen_only_class_mean=float(np.mean([np.mean([w for i, w in zip(ids, v2) if y[i] == c]) for c in held])),
                      items_unseen=[[int(i) for i in ids], v5, v2], **items)
    rms = lambda i: float((Y[i] - t.ay.mu).norm() / (t.translate(X[i]) - t.ay.mu).norm())
    return dict(variants=out, text_head_on_text_unseen_5way=float(np.mean(list(text.values()))), max_pullback_logit_gap=gap,
                amplitude=dict(alpha_from_anchors=t.anchor_amplitude_ratio(), ratio_on_unseen_descriptive=rms(unseen)),
                seen_minus_unseen_logit_at_anchor_mean=dict(plain=float(np.mean(prior[::2])), balanced=float(np.mean(prior[1::2]))))


def macro_ci(v, c, n=2000, seed=0):
    rng = np.random.default_rng(seed)
    g = [v[c == k] for k in np.unique(c)]
    b = np.mean([x[rng.integers(0, len(x), (n, len(x)))].mean(1) for x in g], axis=0)
    return [float(np.quantile(b, q)) for q in (0.025, 0.975)]


def supervised(X, anchors, seen_test, unseen, y):
    """Ceiling for protocol B: balanced probe trained on labelled photographs, unseen topics included."""
    order = np.random.default_rng(0).permutation(unseen)
    halves, got = [np.sort(order[::2]), np.sort(order[1::2])], {}
    for a, b in (halves, halves[::-1]):
        tr, mix = np.concatenate([anchors, a]), np.concatenate([b, seen_test])
        for i, v in zip(mix, predict(train_probe(X[tr], y[tr], balanced=True), X[mix]) == y[mix]):
            got.setdefault(i, []).append(v)
    ids = np.array(sorted(got))
    v = np.array([np.mean(got[i]) for i in ids])
    return float(np.mean([v[y[ids] == c].mean() for c in np.unique(y[ids])]))


def grid_summary(rows):
    """Best seen-topic CV score per (power, floor). No held-out topic is involved."""
    out = {}
    for s, hp in rows:
        k = f"{hp['power']}|{hp['floor']}"
        out[k] = max(out.get(k, 0.0), s)
    return out


def data(cfg):
    return rownorm(exp1.getx(cfg["x_layer"]), cfg["rownorm"]), rownorm(exp1.gety(cfg["y_layer"]), cfg["rownorm"])


def fix(cfg):
    return {**cfg, "x_layer": tuple(cfg["x_layer"])}


def run_split(held, n_jobs=3):
    torch.set_num_threads(4)
    y, seen, unseen, folds = exp1.split(held)
    old = next(s for f in ("primary", "rest_0", "rest_1", "rest_2") for s in json.load(open(f"{ROOT}/results/exp1_{f}.json"))
               if s["held_out"] == [TOPICS[h] for h in held])
    detail = {}
    best = {m: fix(old["methods"][m]["config"]) for m in METHODS}
    best |= select(exp1.getx, exp1.gety, DINO_LAYERS, QWEN_LAYERS, folds, methods=("filtered",), n_jobs=n_jobs, detail=detail)
    out = dict(held_out=old["held_out"], n_seen=len(seen), n_unseen=len(unseen), unseen_ids=unseen.tolist(), chance=old["references"]["chance"], filter_grid_seen_cv=grid_summary(detail["filtered"]),
               retrieval={}, classification_A={}, classification_B={})
    for m in ALL:
        r = exp1.evaluate(best[m], m, seen, unseen, y, held, probe=False)
        X, Y = data(best[m])
        t = build(m, best[m]["hp"]).fit(X[seen], Y[seen])
        out["classification_A"][m] = classify(t, X, Y, seen, np.array([], int), unseen, y, held)
        if m != "filtered":                                  # v2.0 must reproduce exactly
            assert abs(r["mrr"] - old["methods"][m]["mrr"]) < 1e-9, m
            for k in ("image_5way", "image_unseen_only"):
                assert abs(out["classification_A"][m]["variants"]["v20"][k] - old["methods"][m]["skill"][k]) < 1e-9, (m, k)
        else:
            g = t.gamma / t.gamma.max()
            r["modes"] = dict(rank=t.rank, rho_top=t.canonical_corr[:5].tolist(), rho_median=float(t.canonical_corr.median()),
                              effective_modes=float(g.sum() ** 2 / (g ** 2).sum()), dropped=int((t.gamma == 0).sum()))
        out["retrieval"][m] = r
    d = lambda k: np.array(out["retrieval"]["filtered"]["rr"]) - np.array(out["retrieval"][k]["rr"])
    out["filtered_minus"] = {k: dict(mean=float(d(k).mean()), ci=bootstrap_ci(d(k))) for k in METHODS}

    fit, seen_test, folds = carve(seen, y)
    assert not set(fit) & set(seen_test) and not (set(fit) | set(seen_test)) & set(unseen)
    best = select(exp1.getx, exp1.gety, DINO_LAYERS, QWEN_LAYERS, folds, methods=ALL, n_jobs=n_jobs)
    out["n_anchors_B"], out["n_seen_test_B"] = len(fit), len(seen_test)
    for m in (*ALL, "random"):
        cfg = best["filtered"] if m == "random" else best[m]
        X, Y = data(cfg)
        t = build(m, dict(seed=0) if m == "random" else cfg["hp"]).fit(X[fit], Y[fit])
        out["classification_B"][m] = dict(config=cfg, **classify(t, X, Y, fit, seen_test, unseen, y, held))
    out["supervised_macro5"] = supervised(data(best["filtered"])[0], fit, seen_test, unseen, y)
    print(out["held_out"], {m: round(r["mrr"], 4) for m, r in out["retrieval"].items()}, flush=True)
    return out


def summary(splits):
    """All ten hold-outs together. CIs resample items, because one photograph is a test item in several splits."""
    n, y = len(splits), load_topics()
    share = lambda f: sum(bool(f(s)) for s in splits)
    mean = lambda f: float(np.mean([f(s) for s in splits]))
    rr = lambda m: [(s["unseen_ids"], s["retrieval"][m]["rr"], None) for s in splits]
    out = dict(n_splits=n, retrieval={}, filtered_minus={}, classification_A={}, classification_B={}, paired_B={})
    for m in ALL:
        out["retrieval"][m] = dict(mrr=cluster_ci(rr(m)), **{f"{d}_{k}": mean(lambda s: s["retrieval"][m]["retrieval"][d][k])
                                                              for d in ("x2y", "y2x") for k in ("R@1", "R@5", "R@10")})
    for m in METHODS:
        diff = [(a[0], np.array(a[1]) - np.array(b[1]), None) for a, b in zip(rr("filtered"), rr(m))]
        out["filtered_minus"][m] = dict(**cluster_ci(diff), wins=share(lambda s: s["retrieval"]["filtered"]["mrr"] > s["retrieval"][m]["mrr"]),
                                        split_ci_above_zero=share(lambda s: s["filtered_minus"][m]["ci"][0] > 0),
                                        split_ci_below_zero=share(lambda s: s["filtered_minus"][m]["ci"][1] < 0))
    grid = splits[0]["filter_grid_seen_cv"]
    out["filter_grid_seen_cv"] = {k: mean(lambda s: s["filter_grid_seen_cv"][k]) for k in grid}
    var = lambda s, p, m, k: s[f"classification_{p}"][m]["variants"][k]
    for m in ALL:
        out["classification_A"][m] = {k: {q: cluster_ci([(var(s, "A", m, k)["items_unseen"][0], var(s, "A", m, k)["items_unseen"][i], None) for s in splits])
                                          for i, q in ((1, "image_5way"), (2, "image_unseen_only"))} for k in SINGLE + BATCH}
    mix = lambda m, k: [(var(s, "B", m, k)["items_mix"][0], np.array(var(s, "B", m, k)["items_mix"][1]), y[var(s, "B", m, k)["items_mix"][0]]) for s in splits]
    for m in (*ALL, "random"):
        out["classification_B"][m] = {k: dict(macro5=cluster_ci(mix(m, k)), **{q: mean(lambda s: var(s, "B", m, k)[q]) for q in
                                              ("seen_macro", "unseen_macro", "harmonic", "image_5way", "image_unseen_only", "unseen_only_class_mean")})
                                      for k in SINGLE + BATCH}
    # Cheat control: forbid the three seen classes. Seen photographs are then always wrong.
    out["suppress_seen_macro5"] = {m: 0.4 * mean(lambda s: var(s, "B", m, "balanced_amp")["unseen_only_class_mean"]) for m in ALL}
    out["supervised_macro5"] = mean(lambda s: s["supervised_macro5"])
    pairs = {"head: balanced_amp - v20": (("filtered", "balanced_amp"), ("filtered", "v20")),
             **{f"translator: filtered - {m}": (("filtered", "balanced_amp"), (m, "balanced_amp")) for m in METHODS}}
    for name, (a, b) in pairs.items():
        out["paired_B"][name] = dict(**cluster_ci([(u[0], u[1] - v[1], u[2]) for u, v in zip(mix(*a), mix(*b))]),
                                     wins=share(lambda s: var(s, "B", *a)["macro5"] > var(s, "B", *b)["macro5"]))
    out["amplitude"] = {m: dict(alpha=mean(lambda s: s["classification_A"][m]["amplitude"]["alpha_from_anchors"]),
                                ratio_on_unseen=mean(lambda s: s["classification_A"][m]["amplitude"]["ratio_on_unseen_descriptive"]),
                                **{f"logit_gap_{h}": mean(lambda s: s["classification_A"][m]["seen_minus_unseen_logit_at_anchor_mean"][h]) for h in ("plain", "balanced")})
                        for m in ALL}
    return out


def autoregressive_to_diffusion():
    """Same operator on Qwen3.5 -> diffusion LLM, protocol of Experiment 2 with its stored v2.0 configurations."""
    import exp2
    from common import DIFF_LAYERS, feats

    torch.set_num_threads(4)
    idx, folds = exp2.anchors()
    detail, best = {}, json.load(open(f"{ROOT}/results/exp2_config.json"))
    best |= select(lambda l: feats("qwen", "wit", l), lambda l: feats("diff", "wit", l), QWEN_LAYERS, DIFF_LAYERS, folds,
                   methods=("filtered",), n_jobs=3, detail=detail)
    res = {m: exp2.evaluate(best[m], m, idx) for m in ALL}
    old = json.load(open(f"{ROOT}/results/exp2.json"))["methods"]
    assert all(abs(res[m]["mrr"] - old[m]["mrr"]) < 1e-9 for m in METHODS)
    d = lambda k: np.array(res["filtered"]["rr"]) - np.array(res[k]["rr"])
    return dict(methods=res, filter_grid_seen_cv=grid_summary(detail["filtered"]),
                filtered_minus={k: dict(mean=float(d(k).mean()), ci=bootstrap_ci(d(k))) for k in METHODS})


if __name__ == "__main__":
    part = sys.argv[1]
    if part == "summary":                                    # needs parts 0, 1 and 2
        res = [s for i in range(3) for s in json.load(open(f"{ROOT}/results/exp1_v21_{i}.json"))]
        res = summary(sorted(res, key=lambda s: HELD_OUT.index(tuple(TOPICS.index(t) for t in s["held_out"]))))
    else:
        res = autoregressive_to_diffusion() if part == "ar" else [run_split(h) for h in HELD_OUT[int(part)::3]]
    json.dump(res, open(f"{ROOT}/results/exp1_v21_{part}.json", "w"), indent=1)
