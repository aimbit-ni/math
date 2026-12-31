# SPDX-License-Identifier: MIT
"""Diagnostic: is the layer-11 MLP of SmolLM2-135M (and layer 13 of SmolLM2-360M) a 'massive activation' writer?
Measures per-token MLP-output norms on the same calibration text used in Experiment A. Writes results_diag_l11.json."""
import torch

from common import HERE, M135, M360, arc_easy, dump_json, gsm8k, load_model, load_tok, make_chunks, pymods, wikitext

L = 256
tok = load_tok()
ids = torch.cat([make_chunks(tok, d, 12, L) for d in
                 [wikitext("train"), gsm8k("train"), arc_easy("train"), pymods(["fractions.py", "calendar.py"])]])
out = {}
for name, repo, layer in [("A0_135M", M135, 11), ("B_360M", M360, 13)]:
    m = load_model(repo, dtype=torch.float32)
    m.to("cpu")
    store = {}
    hs = [m.model.layers[layer].mlp.register_forward_hook(lambda mod, i, o: store.setdefault("d", []).append(o.float())),
          m.model.layers[layer].post_attention_layernorm.register_forward_pre_hook(lambda mod, i: store.setdefault("u", []).append(i[0].float()))]
    with torch.inference_mode():
        for i in range(0, ids.shape[0], 8):
            m(ids[i:i + 8])
    for h in hs:
        h.remove()
    d, u = torch.cat(store["d"]), torch.cat(store["u"])          # [48, 256, d]
    dn, un = d.norm(dim=-1), u.norm(dim=-1)
    flat = dn.reshape(-1)
    top = flat.topk(20)
    pos = (top.indices % L).tolist()
    toks = [tok.decode([int(ids.reshape(-1)[j])]) for j in top.indices.tolist()]
    share_top1pct = float((flat.sort(descending=True).values[: len(flat) // 100] ** 2).sum() / (flat ** 2).sum())
    out[name] = dict(layer=layer, median_delta_norm=float(flat.median()), max_delta_norm=float(flat.max()),
                     median_resid_norm_before=float(un.median()), max_resid_norm_before=float(un.max()),
                     pos0_median_delta_norm=float(dn[:, 0].median()), nonpos0_median_delta_norm=float(dn[:, 1:].median()),
                     share_of_delta_energy_in_top1pct_tokens=share_top1pct,
                     top20_positions=pos, top20_tokens=toks, top_dim_abs_max=int(d.abs().amax(dim=(0, 1)).argmax()),
                     top_dim_value_max=float(d.abs().amax()))
    out[name]["top_tokens_flat_index"] = top.indices.tolist()
    del m
ia, ib = set(out["A0_135M"]["top_tokens_flat_index"]), set(out["B_360M"]["top_tokens_flat_index"])
out["top20_token_overlap_A11_B13"] = len(ia & ib)
dump_json(out, f"{HERE}/results_diag_l11.json")
for k, v in out.items():
    print(k, v if not isinstance(v, dict) else {kk: vv for kk, vv in v.items() if kk != "top_tokens_flat_index"})
