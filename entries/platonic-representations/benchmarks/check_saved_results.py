#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare EMPIRICAL_VERIFICATION.md with the saved results in results/. Needs only the standard library.

Every row of every results table is rebuilt from the JSON files at the printed precision, and a table row that
no result explains is an error. The headline numbers are also fixed as literals here, so that the report and the
saved results cannot drift together. The topic splits are read from the code that ran the experiments.
"""
import itertools
import json
import math
import os
import sys
import unittest
from decimal import ROUND_HALF_EVEN, Decimal

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(HERE, "part1_modal_and_paradigm"))
import topics  # noqa: E402


def load(*parts):
    with open(os.path.join(HERE, *parts), encoding="utf-8") as f:
        return json.load(f)


P1, REPAIR, ROUTING = (load("results", n + ".json") for n in ("part1_summary", "part2_repair_summary", "part2_routing_summary"))
with open(os.path.join(HERE, "..", "EMPIRICAL_VERIFICATION.md"), encoding="utf-8") as f:
    REPORT = f.read().replace("*", "")                       # without emphasis
V2T, AR, ANCHORS = P1["vision_to_text"]["summary"], P1["autoregressive_to_diffusion"], P1["anchor_selection"]
LATENT, SYSTEMS = P1["weight_space"]["checkpoint_latent"]["settings"], ROUTING["systems"]
SITES = ("early_l2", "massive_l11", "mid_l15", "late_l27", "mid_block_14_16")
METHODS = {"Ridge": "ridge", "Procrustes, unwhitened": "procrustes", "Whitened Procrustes (v2.0)": "whitened", "Mode-filtered (v2.1)": "filtered"}
SPECIALIST = {d: SYSTEMS[f"specialist_{d}_135M"] for d in ("math", "code", "science")}
mean = lambda values: math.fsum(values) / len(values)
pct = lambda x: f"{(100 * Decimal(repr(x))).quantize(Decimal('0.1'), ROUND_HALF_EVEN)} %"      # decimal, because shares such as 0.9645 are exact ties
interval = lambda ci, form: "[" + ", ".join(form.format(v) for v in ci) + "]"
recovery = lambda method, site: REPAIR["sites"][site]["methods"][method]["kl_recovery_pct"]
gain = lambda s, d: math.log(SYSTEMS["B0_base_135M"]["ppl"][d] / s["ppl"][d])
kept = lambda system, d: gain(SYSTEMS[system], d) / gain(SPECIALIST[d], d)


def expected_rows():
    """All results tables of the report, one list of cells per row."""
    for name, key in (("CKA", "cka"), ("mKNN", "mutual_knn")):
        r = P1["null_calibrated_alignment"][key]
        (pool, layer), text_layer = r["best_pair"]
        yield [name, f"{pool}, {layer}", text_layer, *(f"{r[k]:.3f}" for k in ("raw", "null_mean", "tau", "calibrated", "p"))]

    for name, m in METHODS.items():
        r, cells = V2T["retrieval"][m]["mrr"], ["", ""]
        if m != "filtered":
            d = V2T["filtered_minus"][m]
            cells = [f"{d['mean']:+.3f} {interval(d['ci'], '{:+.3f}')}", f"{d['wins']}/{V2T['n_splits']}"]
        yield [name, f"{r['mean']:.3f} {interval(r['ci'], '{:.3f}')}", *cells]
    yield ["Random orthogonal map", f"{mean([s['random_orthogonal_mrr'] for s in P1['vision_to_text']['splits']]):.3f}", "", ""]

    for name, m in (("Ridge", "ridge"), ("Procrustes, unwhitened", "procrustes"), ("Whitened (`p = 0`)", "whitened"), ("Mode-filtered", "filtered")):
        yield [name, *(pct(V2T["classification_A"][m][h]["image_5way"]["mean"]) for h in ("v20", "prototype")),
               *(pct(V2T["classification_B"][m][h]["macro5"]["mean"]) for h in ("v20", "prototype", "sinkhorn"))]

    for name, key in (("Qwen3.5 to diffusion LLM", "autoregressive_to_diffusion"), ("DINOv2 to Qwen3.5", "vision_to_text")):
        a = ANCHORS[key]
        for m in ("16", "128", "256"):
            r = a["mrr"][m]
            wins = f"{a['versus_random'][m]['pivoted_qr']['wins']}/{a['repetitions']}"
            random, qr, longest = (f"{r[k]['mean']:.3f}" for k in ("random", "pivoted_qr", "longest_caption"))
            yield [name, m, random, qr, wins, longest]
        d = a["error_detector_random_anchors"]["128"]
        yield [name, *(f"{d[f'{k}_spearman_{s}']:.2f}" for k in ("rho_perp", "input_norm_baseline") for s in ("all", "unseen"))]

    for h, k in ((8, 0), (8, 4), (16, 0), (16, 4), (16, 12)):
        raw, matched = (LATENT[f"relu_{h}"]["components"][g][str(k)] for g in ("raw", "canonical"))
        yield [h, k, pct(raw["acc"]), pct(matched["acc"]), f"{raw['kl']:.3f}", f"{matched['kl']:.3f}", pct(matched["var_explained"])]

    for r in AR["depth_profile"]:
        if r["x_layer"] in (0, 6, 15, 24):
            yield [f"{r['x_layer']} → {r['y_layer']}", f"{r['mrr']:.3f}", *(f"{r['step_count_spearman'][k]:.3f}" for k in ("transplanted", "native_B"))]

    scan = REPAIR["zeroed_layer_scan"]
    for name, k, form in (("KL", "kl", "{:.3f}"), ("PPL", "ppl", "{:.2f}")):
        cell = lambda i: "{:,.0f}".format(scan[i][k]) if scan[i][k] > 1000 else form.format(scan[i][k])
        middle = [r[k] for r in scan[12:20]]
        yield [name, *map(cell, (0, 2, 8, 11)), f"{form.format(min(middle))} to {form.format(max(middle))}", *map(cell, (27, 28, 29))]

    for name, m in (("Donor, MLP jump, ridge, 3-layer window", "delta_ridge_3window"),
                    ("Donor, MLP jump, whitened Procrustes", "delta_procrustes_whitened"),
                    ("Donor, full residual state", "full_residual_ridge"),
                    ("Label-free tail KL, 40 steps after the window fit", "tailkl_ft_from_3window"),
                    ("Control: own input, no donor", "self_context_ridge"),
                    ("Control: donor with random weights, 3-layer window", "random_donor_3window"),
                    ("Control: donor activations assigned to shuffled tokens", "shuffled_donor_1layer"),
                    ("Control: token fine-tuning, 40 steps, no donor", "lm_ft_no_donor"), ("Map taken from layer ℓ - 1", "backup_free_lm1")):
        yield [name, *(f"{recovery(m, s):.1f}" for s in SITES)]

    size = lambda s: f"{s['active_params_per_token'] / 1e6:.1f}M"
    passed = lambda s: s["composite_exec_pass"]
    yield ["Specialist of the domain", size(SPECIALIST["math"]), *(f"{SPECIALIST[d]['ppl'][d]:.3f}" for d in SPECIALIST),
           ", ".join(str(passed(s)) for s in SPECIALIST.values()) + " of 22"]
    for name, key in (("Base 135M", "B0_base_135M"), ("Midpoint, math and permuted code", "B1_permuted_merge_math+code_perm"),
                      ("Midpoint, math and code", "B1c_aligned_merge_math+code"), ("Dense average of three", "B2_dense_avg_3experts"),
                      ("Logit ensemble of three", "B3_logit_ensemble_3x135M"), ("Top-2 routing, cosine", "B4_hive_moe_top2_cosine_router"),
                      ("Top-2 routing, linear", "B4_hive_moe_top2_linear_router"), ("Dense 360M", "B5_SmolLM2-360M")):
        s = SYSTEMS[key]
        perplexity = [f"{s['ppl'][d]:,.0f}" if s["ppl"][d] > 100 else f"{s['ppl'][d]:.3f}" for d in SPECIALIST]
        yield [name, size(s), *perplexity, f"{passed(s)}/{s['composite_exec_total']}"]
        if key[:2] in ("B2", "B3", "B4", "B5"):
            yield [name, *(pct(kept(key, d)) for d in ("math", "science"))]


class SavedResults(unittest.TestCase):

    def says(self, *phrases):
        for phrase in phrases:
            self.assertTrue(phrase in REPORT, f"not in the report: {phrase}")

    def near(self, value, printed, places=3):
        self.assertEqual(f"{value:.{places}f}", f"{printed:.{places}f}")

    def test_every_table_row_matches_the_saved_results(self):
        tables, rows = REPORT[REPORT.index("# Part I:"):], []
        for line, following in zip(tables.split("\n"), tables.split("\n")[1:] + [""]):
            if line.startswith("|") and not line.startswith("|-") and not following.startswith("|-"):
                rows.append([c.strip() for c in line.strip("|").split("|")])
        expected = [[str(c) for c in row] for row in expected_rows()]
        for row in expected:
            self.assertTrue(row in rows, f"not in the report: {row}")
        for row in rows:
            self.assertTrue(row in expected, f"no saved result explains this row: {row}")
        self.assertEqual(len(rows), len(expected))

    def test_summary_at_the_top(self):
        r, splits = {m: V2T["retrieval"][m]["mrr"]["mean"] for m in METHODS.values()}, P1["vision_to_text"]["splits"]
        better = sum(s["retrieval"]["whitened"]["mrr"] > s["retrieval"]["ridge"]["mrr"] for s in splits)
        over = V2T["filtered_minus"]
        self.assertLess(over["ridge"]["ci"][0] * over["ridge"]["ci"][1], 0)
        wins = sum(recovery("self_context_ridge", s) > recovery("delta_ridge_3window", s) for s in SITES)
        self.assertEqual(wins, 3)
        linear, dense = SYSTEMS["B4_hive_moe_top2_linear_router"], SYSTEMS["B5_SmolLM2-360M"]
        self.says(f"MRR {r['ridge']:.3f} with ridge against {mean([s['chance_mrr'] for s in splits]):.3f} by chance",
                  f"No: {r['whitened']:.3f} against {r['ridge']:.3f}, better in {better} of {len(splits)} splits",
                  f"Yes against whitening ({over['whitened']['mean']:+.3f}), not shown against ridge ({over['ridge']['mean']:+.3f}, interval contains 0)",
                  f"by {recovery('delta_ridge_3window', 'massive_l11'):.1f} % of the KL at layer 11; at three of five sites",
                  f"({pct(kept('B4_hive_moe_top2_linear_router', 'math'))} and {pct(kept('B4_hive_moe_top2_linear_router', 'science'))})",
                  f"({linear['composite_exec_pass']} of 22 against {dense['composite_exec_pass']} of 22)")

    def test_topic_splits(self):
        self.assertEqual(len(topics.SPLITS), math.comb(5, 3))
        self.assertEqual({a for a, _ in topics.SPLITS}, set(itertools.combinations(range(5), 3)))
        for anchors, held_out in topics.SPLITS:
            self.assertEqual((len(set(anchors)), len(set(held_out))), (3, 2))
            self.assertFalse(set(anchors) & set(held_out))
            self.assertEqual(set(anchors) | set(held_out), set(range(5)))
        names = lambda ids: [topics.TOPICS[i] for i in ids]
        saved = {tuple(s["held_out"]): s for s in P1["vision_to_text"]["splits"]}
        self.assertEqual(len(saved), 10)
        labels = load("part1_modal_and_paradigm", "wit_topics.json")
        self.assertEqual(labels["topics"], topics.TOPICS)
        self.assertEqual(len(labels["labels"]), 1024)
        fits = []                                            # the topic that lost the one duplicate caption
        for duplicate in range(5):
            count = [labels["labels"].count(t) - (t == duplicate) for t in range(5)]
            fits.append(all((saved[tuple(names(h))]["n_anchors"], saved[tuple(names(h))]["n_test"]) == (sum(count[t] for t in a), sum(count[t] for t in h))
                            for a, h in topics.SPLITS))
        self.assertEqual(sum(fits), 1)
        for anchors, held_out in topics.SPLITS:
            self.assertEqual(saved[tuple(names(held_out))]["anchor_topics"], names(anchors))

    def test_headlines_of_part_1(self):
        for metric, raw, calibrated in (("cka", 0.325, 0.258), ("mutual_knn", 0.093, 0.081)):
            r = P1["null_calibrated_alignment"][metric]
            self.near(r["raw"], raw), self.near(r["calibrated"], calibrated)
            self.assertAlmostEqual(r["p"], 1 / 201, places=7)
        for m, value, wins in (("ridge", 0.097, 6), ("procrustes", 0.080, 10), ("whitened", 0.071, 9), ("filtered", 0.101, None)):
            self.near(V2T["retrieval"][m]["mrr"]["mean"], value)
            self.near(mean([s["retrieval"][m]["mrr"] for s in P1["vision_to_text"]["splits"]]), value)
            if wins is not None:
                self.assertEqual(sum(s["retrieval"]["filtered"]["mrr"] > s["retrieval"][m]["mrr"] for s in P1["vision_to_text"]["splits"]), wins)
        self.assertEqual(sum(s["retrieval"]["whitened"]["mrr"] > s["retrieval"]["ridge"]["mrr"] for s in P1["vision_to_text"]["splits"]), 0)
        self.near(100 * V2T["classification_A"]["whitened"]["prototype"]["image_5way"]["mean"], 54.4, 1)
        self.near(100 * V2T["classification_B"]["whitened"]["prototype"]["macro5"]["mean"], 68.1, 1)
        qr = ANCHORS["autoregressive_to_diffusion"]
        self.near(qr["mrr"]["128"]["random"]["mean"], 0.371), self.near(qr["mrr"]["128"]["pivoted_qr"]["mean"], 0.616)
        self.assertEqual([qr["versus_random"][m]["pivoted_qr"]["wins"] for m in ("16", "32", "64", "128", "256")], [20] * 5)
        width16 = LATENT["relu_16"]["components"]
        self.near(100 * width16["canonical"]["0"]["acc"], 85.9, 1)
        self.near(width16["raw"]["0"]["kl"], 1.438), self.near(width16["canonical"]["0"]["kl"], 0.111)
        depth = {(r["x_layer"], r["y_layer"]): r["mrr"] for r in AR["depth_profile"]}
        self.near(depth[0, 0], 0.998), self.near(depth[15, 16], 0.120)

    def test_headlines_of_part_2(self):
        methods = REPAIR["sites"]["massive_l11"]["methods"]
        self.near(REPAIR["intact_ppl"], 15.41, 2)
        self.near(methods["damaged"]["ppl"], 183.91, 2), self.near(REPAIR["zeroed_layer_scan"][11]["ppl"], 183.91, 2)
        self.near(methods["delta_ridge_3window"]["ppl"], 15.97, 2)
        self.near(recovery("delta_ridge_3window", "massive_l11"), 98.6, 1), self.near(recovery("random_donor_3window", "massive_l11"), 65.5, 1)
        for site, value in zip(("early_l2", "massive_l11", "mid_l15", "mid_block_14_16"), (75.3, 79.1, 72.0, 78.0)):
            self.near(recovery("self_context_ridge", site), value, 1)
        for site in REPAIR["sites"].values():                # recovery is one minus the ratio of the two divergences
            for name, m in site["methods"].items():
                if name != "damaged":
                    self.assertAlmostEqual(m["kl_recovery_pct"], 100 * (1 - m["kl"] / site["methods"]["damaged"]["kl"]), places=3)
        linear, dense = SYSTEMS["B4_hive_moe_top2_linear_router"], SYSTEMS["B5_SmolLM2-360M"]
        self.near(linear["ppl"]["math"], 3.880), self.near(linear["ppl"]["science"], 5.170)
        self.near(100 * kept("B4_hive_moe_top2_linear_router", "math"), 96.7, 1), self.near(100 * kept("B4_hive_moe_top2_linear_router", "science"), 99.1, 1)
        self.assertEqual((linear["composite_exec_pass"], dense["composite_exec_pass"], dense["composite_exec_total"]), (7, 16, 22))
        for s in SYSTEMS.values():
            if "composite_tasks" in s:
                self.assertEqual((sum(s["composite_tasks"].values()), len(s["composite_tasks"])), (s["composite_exec_pass"], 22))

    def test_numbers_in_the_text_of_part_1(self):
        best, fixed = V2T["classification_B"]["whitened"]["prototype"]["macro5"], V2T["classification_B"]["filtered"]["balanced_amp"]
        percent = lambda r: f"{pct(r['mean'])} [{100 * r['ci'][0]:.1f}, {100 * r['ci'][1]:.1f}]"
        self.says(percent(best), percent(fixed["macro5"]), f"unseen classes in {pct(fixed['unseen_macro'])} of cases", f"photographs reaches {pct(V2T['supervised_macro5'])}")
        heads = ("v20", "balanced", "amp", "balanced_amp", "prototype")
        cells = {(m, h): V2T["classification_B"][m][h]["macro5"]["mean"] for m in METHODS.values() for h in heads}
        self.assertEqual((len(cells), max(cells, key=cells.get)), (20, ("whitened", "prototype")))
        ridge = [s["retrieval"]["filtered"]["config"]["hp"] for s in P1["vision_to_text"]["splits"]]
        self.assertEqual(sum(h["power"] == 1 and h["floor"] == 0 for h in ridge), 3)
        self.says("ridge setting in 3 of 10 splits")
        for m in ("16", "32", "64", "128", "256"):
            r = ANCHORS["vision_to_text"]["mrr"][m]
            self.assertGreater(r["longest_caption"]["mean"], r["pivoted_qr"]["mean"])
        exact = ANCHORS["vision_to_text"]["exact_fit_single_topic_anchors"]["256"]
        self.says(f"`{exact['anchor_error']:.0e}`", f"`{exact['unseen_error']:.2f}` on unseen topics")
        relu, pairs = LATENT["relu_16"], P1["weight_space"]["pairs_of_128_neurons"]["relu"]
        codes = [relu["components"]["canonical"][k]["acc"] for k in ("1", "2", "4", "8", "12")]
        self.says(f"1 to 12 components gave {pct(min(codes))} to {pct(max(codes))}")
        explained = [s["components"]["canonical"]["12"]["var_explained"] for s in LATENT.values()]
        self.says(f"explained {100 * min(explained):.0f} % to {100 * max(explained):.0f} % of the held-out variance over all four settings")
        self.assertEqual(round(relu["components"]["raw"]["0"]["kl"] / relu["components"]["canonical"]["0"]["kl"]), 13)
        for s in LATENT.values():
            self.assertGreater(s["nearest_checkpoint"]["acc"], max(r["acc"] for r in s["components"]["canonical"].values()))
        self.says(f"{pct(pairs['naive']['acc'])} against {pct(pairs['theta1']['acc'])}")
        probes, tasks = AR["methods"]["whitened"]["probes"], P1["shared_backbone"]["tasks"]
        topic, arc = probes["math_vs_science"], probes["arc_easy_vs_challenge"]
        self.says(f"reached {pct(topic['transplanted'])} after whitened transplantation (native {pct(topic['native_B'])})",
                  f"reached {pct(arc['transplanted'])} (native {pct(arc['native_B'])}, majority {pct(arc['majority'])})")
        points = lambda r, sign: f"{sign * 100 * r['mean']:{'+' if sign > 0 else ''}.1f} points {interval([100 * v for v in r['ci']], '{:+.1f}')}"
        self.says(points(tasks["seven_way_topic"]["hive_minus_head_A_alone"], 1), points(tasks["gsm8k_4plus_steps"]["hive_minus_head_A_alone"], -1))

    def test_numbers_in_the_text_of_part_2(self):
        d, data = REPAIR["layer_11_diagnostic"]["A0_135M"], REPAIR["data"]
        self.says(f"{data['cal_tokens']:,} tokens", f"{data['eval_tokens']:,} tokens", f"None of the {data['eval_13grams']:,} evaluation 13-grams")
        self.assertEqual(data["shared_13grams_cal_eval"], 0)
        self.says(f"median norm {d['pos0_median_delta_norm']:,.0f} there against {d['nonpos0_median_delta_norm']:.1f} at other positions",
                  f"coordinate {d['top_dim_abs_max']} reaching {d['top_dim_value_max']:,.0f}",
                  f"hold {100 * d['share_of_delta_energy_in_top1pct_tokens']:.2f} % of the energy")
        l11 = REPAIR["sites"]["massive_l11"]["methods"]
        self.says(f"took {l11['delta_ridge_3window']['repair_s']:.1f} s", f"PPL from {l11['damaged']['ppl']:.2f} to {l11['delta_ridge_3window']['ppl']:.2f}",
                  f"fine-tuning ended at {l11['lm_ft_no_donor']['ppl']:.2f}")
        gap = [recovery("delta_ridge_3window", s) - recovery("random_donor_3window", s) for s in SITES]
        self.says(f"adds {min(gap):.0f} to {max(gap):.0f} points at every site")
        donors = ("delta_ridge_1layer", "delta_ridge_3window", "delta_procrustes_whitened", "full_residual_ridge", "tailkl_ft_from_3window")
        for s in SITES:
            self.assertEqual(recovery("self_context_ridge", s) > max(recovery(m, s) for m in donors), s in ("early_l2", "mid_l15", "mid_block_14_16"))
        tail = [recovery("tailkl_ft_from_3window", s) - recovery("delta_ridge_3window", s) for s in SITES]
        self.says(f"gained {tail[0]:.1f} points at layer 2 and between {min(tail[1:]):.1f} and {max(tail[1:]):+.1f} points elsewhere")
        self.says(f"gave {recovery('backup_free_pooled3', 'mid_block_14_16'):.1f} % on the block")
        l15 = REPAIR["sites"]["mid_l15"]["methods"]
        self.says(f"token fine-tuning reached PPL {l15['lm_ft_no_donor']['ppl']:.2f}")
        self.assertLess(l15["lm_ft_no_donor"]["ppl"], REPAIR["intact_ppl"])
        self.assertGreater(l15["lm_ft_no_donor"]["kl"], l15["damaged"]["kl"])
        full = l15["full_residual_ridge"]["layers"]["15"]
        self.says(f"$R^2(h) = {full['r2_holdout_cal_on_h']:.3f}$", f"= {full['cal_r2_Yhat_vs_true_delta']:.2f}$")
        check = ROUTING["permutation_invariance_check"]
        self.says(f"`{check['max_abs_logit_diff']:.1e}`", f"maximum logit of {check['max_abs_logit']:.1f}")
        shared = ROUTING["data"]["shared_13grams_train_vs_test"]
        a, b, c = (f"{shared[d][0]} of {shared[d][1]:,}" for d in SPECIALIST)
        self.says(f"{a} for mathematics, {b} for code and {c} for science")
        accuracy = [100 * s["arc_easy_test_acc"] for s in SYSTEMS.values()]
        self.says(f"lay between {min(accuracy):.0f} % and {max(accuracy):.0f} % for every system")


if __name__ == "__main__":
    unittest.main()
