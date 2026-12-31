#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Condense the raw outputs of Part I and Part II into the three files in results/.

Usage: build_summaries.py [--part1 DIR] [--part2 DIR] [--out DIR]

--part1 is the folder with the outputs of part1_modal_and_paradigm (default: its results/ folder), --part2 the
folder with results_a.json, results_a_massive_l11.json, results_diag_l11.json and results_b.json. Per-item
scores, hyperparameter sweeps, generated texts and timings of single steps are dropped. Numbers are rounded to
seven significant digits. Needs only the standard library.
"""
import argparse
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
METHODS = ("ridge", "procrustes", "whitened", "filtered")


def rounded(o):
    if isinstance(o, dict):
        return {k: rounded(v) for k, v in o.items()}
    if isinstance(o, list):
        return [rounded(v) for v in o]
    return float(f"{o:.7g}") if isinstance(o, float) else o


def dumps(o, indent=0, width=150):
    """JSON with every object that fits on one line kept on one line."""
    line = json.dumps(o, ensure_ascii=False)
    if not isinstance(o, (dict, list)) or indent + len(line) <= width:
        return line
    pad, inner = " " * indent, " " * (indent + 1)
    if isinstance(o, dict):
        return "{\n" + ",\n".join(f"{inner}{json.dumps(k)}: {dumps(v, indent + 1)}" for k, v in o.items()) + f"\n{pad}}}"
    return "[\n" + ",\n".join(inner + dumps(v, indent + 1) for v in o) + f"\n{pad}]"


def write(path, o):
    text = dumps(rounded(o)) + "\n"
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(f"{path}: {len(text.encode()) / 1024:.1f} KiB")


def pick(d, *keys):
    return {k: d[k] for k in keys if k in d}


def means(o):
    """{mean, std, ...} -> mean, recursively."""
    if isinstance(o, dict):
        return o["mean"] if "mean" in o and "ci" not in o else {k: means(v) for k, v in o.items()}
    return [means(v) for v in o] if isinstance(o, list) else o


def part1(folder):
    def load(name):
        with open(os.path.join(folder, name + ".json"), encoding="utf-8") as f:
            return json.load(f)

    old = load("exp1_primary") + [s for i in range(3) for s in load(f"exp1_rest_{i}")]
    new = {tuple(s["held_out"]): s for i in range(3) for s in load(f"exp1_v21_{i}")}
    splits = []
    for o in old:
        s = new[tuple(o["held_out"])]
        splits.append(dict(
            anchor_topics=o["anchor_topics"], held_out=o["held_out"], n_anchors=o["n_seen"], n_test=o["n_unseen"], chance_mrr=o["references"]["chance"]["MRR"],
            random_orthogonal_mrr=o["methods"]["random"]["mrr"], supervised_macro5=s["supervised_macro5"],
            retrieval={m: pick(s["retrieval"][m], "mrr", "mrr_ci", "config") for m in METHODS}, filtered_minus=s["filtered_minus"],
            unseen_images_5way={m: {k: v["image_5way"] for k, v in s["classification_A"][m]["variants"].items()} for m in METHODS},
            balanced_5way={m: {k: v["macro5"] for k, v in s["classification_B"][m]["variants"].items()} for m in METHODS}))
    summary = load("exp1_v21_summary")
    exp2, ar = load("exp2"), load("exp1_v21_ar")

    def anchors(name):
        d = load(name)
        detector = lambda c: {f"{k}_{s}": c["certificate"][k][e]["mean"] for k in ("rho_perp", "input_norm_baseline")
                              for s, e in (("spearman_all", "spearman_error"), ("spearman_unseen", "spearman_error_unseen_only"))}
        exact = lambda c: {k: c["saturated"][k]["mean"] for k in ("anchor_error", "unseen_error")}
        return dict(repetitions=d["reps"], mrr={m: {a: c["regularised"]["mrr"] for a, c in arms.items()} for m, arms in d["table"].items()},
                    versus_random=d["paired"], error_detector_random_anchors={m: detector(arms["random"]) for m, arms in d["table"].items()},
                    exact_fit_single_topic_anchors={m: exact(arms["starved"]) for m, arms in d["table"].items()})

    theta, latent = load("exp4_theta"), load("exp4_theta_latent")
    latent_row = lambda r: dict(**{k: r[k]["mean"] for k in ("acc", "loss", "kl")}, **({"var_explained": r["var_explained"]["mean"]} if "var_explained" in r else {}))
    fixed = {}
    for name in ("environment", "model_checks"):              # notes on the run, written by hand
        if os.path.exists(os.path.join(folder, name + ".json")):
            fixed[name] = load(name)
    return dict(
        **fixed,
        null_calibrated_alignment=load("null_calibration"),
        vision_to_text=dict(summary={k: v for k, v in summary.items() if k != "filter_grid_seen_cv"}, splits=splits),
        autoregressive_to_diffusion=dict(
            methods={m: dict(**pick(r, "n_anchors", "n_test", "mrr", "mrr_ci", "config"), **({"probes": means(r["probes"])} if m == "whitened" else {}))
                     for m, r in ar["methods"].items()},
            filtered_minus=ar["filtered_minus"], chance=exp2["chance"],
            depth_profile=[dict(x_layer=r["x_layer"], y_layer=r["y_layer"], mrr=r["mrr"], step_count_spearman=means(r["probes"]["gsm8k_step_count_spearman"]))
                           for r in exp2["depth_profile"]]),
        anchor_selection=dict(vision_to_text=anchors("exp3_modal"), autoregressive_to_diffusion=anchors("exp3_paradigm")),
        weight_space=dict(
            pairs_of_128_neurons={a: means({k: v for k, v in theta[a].items() if not k.startswith("path_")}) for a in ("relu", "gelu")},
            pairs_by_width=means(load("exp4_width")),
            checkpoint_latent=dict(**pick(latent, "models", "folds", "layer"), settings={
                name: dict(n_parameters=s["n_parameters"], **{k: latent_row(s[k]) for k in ("original", "nearest_checkpoint", "other_checkpoint")},
                           components={g: {k: latent_row(r) for k, r in rows.items()} for g, rows in s["latent"].items()}) for name, s in latent["settings"].items()})),
        shared_backbone=means(load("exp4_hive")))


def part2(folder):
    def load(name):
        with open(os.path.join(folder, name + ".json"), encoding="utf-8") as f:
            return json.load(f)

    main, l11 = load("results_a"), load("results_a_massive_l11")

    def method(m):
        r = m["metrics"]
        out = dict(**pick(r, "ppl", "kl", "kl_recovery_pct"), kl_by_domain=[d["kl"] for d in r["per_domain"].values()], repair_s=m["repair_s"])
        info = m.get("info")
        if isinstance(info, dict):
            keep = ("donor_layer", "calib_layers_A", "r2_holdout_cal", "r2_holdout_cal_on_h", "cal_r2_Yhat_vs_true_delta")
            layers = {k: pick(v, *keep) for k, v in info.items() if isinstance(v, dict)}
            out.update(layers=layers) if layers else out.update(info)
        return out

    sites = {**main["sites"], **l11["sites"]}
    repair = dict(
        config={k: v for k, v in main["config"].items() if k != "sites"}, data=main["data"], models=main["models"], intact_ppl=main["intact"]["ppl"],
        zeroed_layer_scan=main["ucurve_single_layer_down_proj_zeroed"], layer_11_diagnostic={
            k: {a: b for a, b in v.items() if not a.startswith("top20") and a != "top_tokens_flat_index"} | {"top20_positions": v["top20_positions"]}
            for k, v in load("results_diag_l11").items() if isinstance(v, dict)},
        skip_stream={**main["skip_stream_dominance"], **l11["skip_stream_dominance"]},
        sites={n: dict(layers=s["layers"], methods={k: method(m) for k, m in s["methods"].items()}) for n, s in sites.items()})

    b = load("results_b")
    keep = ("active_params_per_token", "ppl", "arc_easy_test_acc", "composite_exec_pass", "composite_exec_total", "gsm8k_test40_greedy_acc", "routing_top1_share")
    routing = {**{k: b[k] for k in ("config", "data", "expert_training", "shared_bus_max_abs_param_diff", "permutation_invariance_check", "param_accounting")},
               "router_domain_accuracy_on_held_out_training_windows": b["router_token_domain_accuracy_on_heldout_train_windows"],
               "systems": {n: {**pick(s, *keep), **({"composite_tasks": {t: r["passed"] for t, r in s["composite_samples"].items()}} if "composite_samples" in s else {})}
                           for n, s in b["systems"].items()}}
    return repair, routing


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--part1", default=os.path.join(HERE, "part1_modal_and_paradigm", "results"))
    ap.add_argument("--part2", default=os.path.join(HERE, "part2_repair_and_routing"))
    ap.add_argument("--out", default=os.path.join(HERE, "results"))
    args = ap.parse_args()
    repair, routing = part2(args.part2)
    write(os.path.join(args.out, "part1_summary.json"), part1(args.part1))
    write(os.path.join(args.out, "part2_repair_summary.json"), repair)
    write(os.path.join(args.out, "part2_routing_summary.json"), routing)
