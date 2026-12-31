# SPDX-License-Identifier: MIT
"""Real models and real datasets used by the lab. No synthetic data anywhere in this file."""
import functools
import glob
import importlib.util
import json
import os
import random
import re
import sys

import torch

# HF_LOCAL_FILES_ONLY=1: use only what is already in the Hugging Face cache.
LOCAL_ONLY = os.environ.get("HF_LOCAL_FILES_ONLY", "0") == "1"
DEFAULT_DEVICE = "cuda" if torch.cuda.is_available() else ("mps" if torch.backends.mps.is_available() else "cpu")
QWEN35 = os.environ.get("QWEN35_PATH")        # optional local folder with config, tokenizer and safetensors
DIFFUSION = "dllm-hub/Qwen3-0.6B-diffusion-bd3lm-v0.1"
DINO = "facebook/dinov2-base"
N_DOMAIN = 400
MAX_TOKENS = 256


# --------------------------------------------------------------------------- data
def load_wit():
    from datasets import load_dataset

    ds = load_dataset("minhuh/prh", revision="wit_1024", split="train")
    return ds, [x[0] for x in ds.select_columns(["text"])["text"]]


def load_gsm8k(n=N_DOMAIN, seed=0):
    from datasets import load_dataset

    ds = load_dataset("openai/gsm8k", "main", split="train")
    idx = list(range(len(ds)))
    random.Random(seed).shuffle(idx)
    out, seen = [], set()
    for i in idx:
        row = ds[i]
        if row["question"] in seen:
            continue
        seen.add(row["question"])
        # Number of reasoning steps = number of calculator annotations in the gold solution.
        out.append({"text": row["question"], "steps": len(re.findall(r"<<", row["answer"]))})
        if len(out) == n:
            break
    return out


def load_arc(n=N_DOMAIN, seed=0):
    """Half ARC-Easy, half ARC-Challenge: the subset name is a real difficulty label."""
    from datasets import load_dataset

    out, seen = [], set()
    for hard, cfg in enumerate(["ARC-Easy", "ARC-Challenge"]):
        ds = load_dataset("allenai/ai2_arc", cfg, split="train")
        idx = list(range(len(ds)))
        random.Random(seed).shuffle(idx)
        k = 0
        for i in idx:
            r = ds[i]
            if r["question"] in seen:
                continue
            seen.add(r["question"])
            opts = "\n".join(f"{a}. {t}" for a, t in zip(r["choices"]["label"], r["choices"]["text"]))
            out.append({"text": r["question"] + "\n" + opts, "hard": hard})
            k += 1
            if k == n // 2:
                break
    return out


# --------------------------------------------------------------------------- models
def qwen35_path():
    if QWEN35:
        return QWEN35
    from huggingface_hub import snapshot_download

    return snapshot_download(os.environ.get("QWEN35_REPO", "Qwen/Qwen3.5-0.8B"), local_files_only=LOCAL_ONLY)


def load_qwen35(device=DEFAULT_DEVICE, dtype=torch.float32):
    """Qwen3.5-0.8B text backbone.

    transformers 4.57.1 has no `qwen3_5` class. Its `Qwen3NextModel` (MoE off) is the same
    network with one storage difference: it interleaves q,k,v,z and b,a per head in a single
    projection. We permute the rows accordingly. On eight GSM8K problems the logits agree with the
    independent MLX implementation (`model_checks` in results/part1_summary.json).
    """
    from safetensors.torch import load_file
    from transformers import AutoTokenizer, Qwen3NextConfig, Qwen3NextModel
    from transformers.models.qwen3_next.modeling_qwen3_next import torch_chunk_gated_delta_rule

    path = qwen35_path()
    c = json.load(open(f"{path}/config.json"))["text_config"]
    keep = ("attention_bias attention_dropout head_dim hidden_act hidden_size intermediate_size layer_types "
            "linear_conv_kernel_dim linear_key_head_dim linear_num_key_heads linear_num_value_heads "
            "linear_value_head_dim num_attention_heads num_hidden_layers num_key_value_heads rms_norm_eps "
            "vocab_size").split()
    cfg = Qwen3NextConfig(**{k: c[k] for k in keep}, num_experts=0, tie_word_embeddings=True,
                          rope_theta=c["rope_parameters"]["rope_theta"],
                          partial_rotary_factor=c["rope_parameters"]["partial_rotary_factor"])
    cfg._attn_implementation = "eager"
    raw = {}
    for shard in sorted(glob.glob(f"{glob.escape(path)}/*.safetensors")):
        raw.update(load_file(shard))
    pre = "model.language_model."
    sd = {k[len(pre):]: v.to(dtype) for k, v in raw.items() if k.startswith(pre)}
    h, dk = cfg.linear_num_key_heads, cfg.linear_key_head_dim
    for i in range(cfg.num_hidden_layers):
        p = f"layers.{i}.linear_attn."
        if p + "in_proj_qkv.weight" not in sd:
            continue
        q, k, v = sd.pop(p + "in_proj_qkv.weight").chunk(3)
        z = sd.pop(p + "in_proj_z.weight")
        sd[p + "in_proj_qkvz.weight"] = torch.cat(
            [t.view(h, dk, -1) for t in (q, k, v, z)], dim=1).reshape(4 * h * dk, -1)
        b, a = sd.pop(p + "in_proj_b.weight"), sd.pop(p + "in_proj_a.weight")
        sd[p + "in_proj_ba.weight"] = torch.stack([b, a], dim=1).reshape(2 * h, -1)
    # RMSNorm gains are stored zero-centred (gain = 1 + w) in both formats: no shift needed.
    model = Qwen3NextModel(cfg).to(dtype)
    # The chunked delta rule is exact for every chunk size; 16 needs far fewer GPU dispatches than 64.
    for layer in model.layers:
        if hasattr(layer, "linear_attn"):
            layer.linear_attn.chunk_gated_delta_rule = functools.partial(torch_chunk_gated_delta_rule, chunk_size=16)
    model.load_state_dict(sd, strict=True)
    tok = AutoTokenizer.from_pretrained(path)
    tok.padding_side = "right"
    return model.eval().to(device), tok


def load_diffusion(device=DEFAULT_DEVICE, dtype=torch.float32, with_head=False):
    """Block-diffusion LLM: bidirectional attention, padding-only mask (see modeling_qwen3.py)."""
    from huggingface_hub import snapshot_download
    from transformers import AutoTokenizer

    # Import the snapshot's model file directly: AutoModel's import scanner demands the package
    # `dllm`, which the file uses only in its `__main__` demo.
    path = os.path.join(snapshot_download(DIFFUSION, local_files_only=LOCAL_ONLY), "modeling_qwen3.py")
    spec = importlib.util.spec_from_file_location("a2d_modeling_qwen3", path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    lm = mod.A2DQwen3LMHeadModel.from_pretrained(DIFFUSION, dtype=dtype, local_files_only=LOCAL_ONLY)
    model = lm if with_head else lm.model
    tok = AutoTokenizer.from_pretrained(DIFFUSION, local_files_only=LOCAL_ONLY)
    tok.padding_side = "right"
    return model.eval().to(device), tok


def load_dino(device=DEFAULT_DEVICE, dtype=torch.float32):
    from transformers import AutoImageProcessor, AutoModel

    proc = AutoImageProcessor.from_pretrained(DINO, use_fast=True, local_files_only=LOCAL_ONLY)
    return AutoModel.from_pretrained(DINO, dtype=dtype, local_files_only=LOCAL_ONLY).eval().to(device), proc
