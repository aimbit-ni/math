# SPDX-License-Identifier: MIT
"""Extract mean-pooled hidden states of every layer once and cache them. Usage: extract_features.py qwen|diff|dino"""
import sys
import time

import torch

from assets import DEFAULT_DEVICE, MAX_TOKENS, load_arc, load_dino, load_diffusion, load_gsm8k, load_qwen35, load_wit
from common import ROOT

CORPORA = {"wit": lambda: load_wit()[1], "gsm8k": lambda: [r["text"] for r in load_gsm8k()],
           "arc": lambda: [r["text"] for r in load_arc()]}


def hook_layers(embed, layers):
    """Collect embedding output and every block output, whether or not the model returns hidden states."""
    store = []
    take = lambda _m, _i, o: store.append(o[0] if isinstance(o, tuple) else o)
    return store, [m.register_forward_hook(take) for m in [embed, *layers]]


@torch.no_grad()
def text(model, tok, texts, bs=16):
    store, _ = hook_layers(model.embed_tokens, model.layers)
    order = sorted(range(len(texts)), key=lambda i: len(texts[i]))   # less padding; order restored below
    out, trunc = None, 0
    for s in range(0, len(order), bs):
        idx = order[s:s + bs]
        enc = tok([texts[i] for i in idx], return_tensors="pt", padding=True, truncation=True, max_length=MAX_TOKENS)
        trunc += int((enc.attention_mask.sum(1) >= MAX_TOKENS).sum())
        mask = enc.attention_mask.to(DEFAULT_DEVICE)
        store.clear()
        model(input_ids=enc.input_ids.to(DEFAULT_DEVICE), attention_mask=mask, use_cache=False)
        w = mask[..., None].float()
        pooled = torch.stack([(h.float() * w).sum(1) / w.sum(1) for h in store], 1).cpu()
        if out is None:
            out = torch.zeros(len(texts), *pooled.shape[1:])
        out[idx] = pooled
        if DEFAULT_DEVICE == "mps":
            torch.mps.empty_cache()
    assert torch.isfinite(out).all()
    return out, trunc


@torch.no_grad()
def images(model, proc, ds, bs=16):
    cls, patch = [], []
    for s in range(0, len(ds), bs):
        px = proc(images=[im.convert("RGB") for im in ds[s:s + bs]["image"]], return_tensors="pt").pixel_values
        hs = model(pixel_values=px.to(DEFAULT_DEVICE), output_hidden_states=True).hidden_states
        cls.append(torch.stack([h[:, 0] for h in hs], 1).float().cpu())
        patch.append(torch.stack([h[:, 1:].mean(1) for h in hs], 1).float().cpu())
    cls, patch = torch.cat(cls), torch.cat(patch)
    assert torch.isfinite(cls).all() and torch.isfinite(patch).all()
    return cls, patch


if __name__ == "__main__":
    which, t0 = sys.argv[1], time.time()
    if which == "dino":
        m, p = load_dino()
        c, q = images(m, p, load_wit()[0])
        torch.save({"cls": c, "patch": q}, f"{ROOT}/cache/dino_wit.pt")
        print("dino", c.shape, q.shape)
    else:
        m, tok = (load_qwen35 if which == "qwen" else load_diffusion)()
        for name, get in CORPORA.items():
            f, trunc = text(m, tok, get())
            torch.save({"mean": f, "truncated": trunc}, f"{ROOT}/cache/{which}_{name}.pt")
            print(which, name, tuple(f.shape), "truncated", trunc, f"{time.time() - t0:.0f}s", flush=True)
    print(f"{which} done {time.time() - t0:.0f}s on {DEFAULT_DEVICE}")
