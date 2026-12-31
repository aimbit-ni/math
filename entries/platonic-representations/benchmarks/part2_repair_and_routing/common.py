# SPDX-License-Identifier: MIT
"""Shared utilities of the repair and routing experiments (real checkpoints, real data, no mocks).

Data sources. The three datasets come from the local Hugging Face cache if they are there, otherwise
`datasets.load_dataset` downloads them:
  * openai/gsm8k        (train / test parquet)
  * allenai/ai2_arc     (ARC-Easy train / test parquet)
  * Salesforce/wikitext (wikitext-2-raw-v1 train / test parquet)
  * CPython stdlib modules of the running interpreter (disjoint module lists per split). The reported
    numbers used Python 3.13.11; another version changes these texts slightly.
"""
import glob
import json
import os
import sysconfig
import time

import numpy as np
import pandas as pd
import torch
from huggingface_hub.constants import HF_HUB_CACHE as HUB
from transformers import AutoModelForCausalLM, AutoTokenizer, DynamicCache

M135 = "HuggingFaceTB/SmolLM2-135M"
M360 = "HuggingFaceTB/SmolLM2-360M"
DEV = "cuda" if torch.cuda.is_available() else ("mps" if torch.backends.mps.is_available() else "cpu")
STDLIB = sysconfig.get_paths()["stdlib"]
HERE = os.path.dirname(os.path.abspath(__file__))


def now():
    if DEV == "mps":
        torch.mps.synchronize()
    elif DEV == "cuda":
        torch.cuda.synchronize()
    return time.perf_counter()


def _snap(repo_dir, pattern):
    """Path of a file in the local Hugging Face cache, or None."""
    fs = sorted(glob.glob(os.path.join(glob.escape(HUB), repo_dir, "snapshots", "*", pattern)))
    return fs[0] if fs else None


def _table(repo, config, split):
    """One split as a DataFrame, from the local cache or through `datasets`. Both give the same rows in the same order."""
    path = _snap("datasets--" + repo.replace("/", "--"), f"{config}/{split}-00000-of-00001.parquet")
    if path is not None:
        return pd.read_parquet(path)
    from datasets import load_dataset

    return load_dataset(repo, config, split=split).to_pandas()


# ----------------------------------------------------------------------------- data
def gsm8k(split):
    df = _table("openai/gsm8k", "main", split)
    return [f"Question: {q}\nAnswer: {a}" for q, a in zip(df.question, df.answer)]


def gsm8k_qa(split):
    df = _table("openai/gsm8k", "main", split)
    return list(zip(df.question, df.answer))


def arc_items(split):
    df = _table("allenai/ai2_arc", "ARC-Easy", split)
    items = []
    for q, ch, k in zip(df.question, df.choices, df.answerKey):
        labels, texts = list(ch["label"]), list(ch["text"])
        if k not in labels:
            continue
        items.append(dict(q=q, labels=labels, texts=texts, key=k))
    return items


def arc_prompt(it):
    opts = " ".join(f"{l}) {t}" for l, t in zip(it["labels"], it["texts"]))
    return f"Question: {it['q']}\nChoices: {opts}\nAnswer:"


def arc_easy(split):
    out = []
    for it in arc_items(split):
        i = it["labels"].index(it["key"])
        out.append(f"{arc_prompt(it)} {it['key']}) {it['texts'][i]}")
    return out


_WT_FIX = [(" @-@ ", "-"), (" @,@ ", ","), (" @.@ ", "."), (" , ", ", "), (" . ", ". "),
           (" ; ", "; "), (" : ", ": "), (" 's", "'s"), ("( ", "("), (" )", ")"), (" n't", "n't")]


def wikitext(split, min_len=300):
    df = _table("Salesforce/wikitext", "wikitext-2-raw-v1", split)
    paras = []
    for line in df.text:
        s = line.strip()
        if not s or s.startswith("=") or len(s) < min_len:
            continue
        for a, b in _WT_FIX:
            s = s.replace(a, b)
        paras.append(s)
    return paras


def pymods(names):
    """Read CPython stdlib modules; strip the leading comment/licence block."""
    texts = []
    for n in names:
        p = os.path.join(STDLIB, n)
        t = open(p, encoding="utf-8").read()
        lines = t.split("\n")
        i = 0
        while i < len(lines) and (lines[i].startswith("#") or not lines[i].strip()):
            i += 1
        texts.append("\n".join(lines[i:]))
    return texts


def load_tok():
    tok = AutoTokenizer.from_pretrained(M135)
    if tok.pad_token is None:
        tok.pad_token = tok.eos_token
    tok.padding_side = "left"
    return tok


def token_stream(tok, docs, max_tokens=None, sep="\n\n"):
    ids = []
    for d in docs:
        ids.extend(tok.encode(d + sep))
        if max_tokens and len(ids) >= max_tokens:
            break
    return ids


def make_chunks(tok, docs, n_chunks, L):
    ids = token_stream(tok, docs, n_chunks * L)
    assert len(ids) >= n_chunks * L, (len(ids), n_chunks * L)
    return torch.tensor(ids[: n_chunks * L]).view(n_chunks, L)


def ngram_overlap(a, b, n=13):
    """Number of distinct token n-grams of b that also occur in a (leakage check)."""
    def grams(x):
        x = x.reshape(-1).tolist()
        return {tuple(x[i:i + n]) for i in range(len(x) - n + 1)}
    ga, gb = grams(a), grams(b)
    return len(ga & gb), len(gb)


# ----------------------------------------------------------------------------- models
def load_model(repo, dtype=torch.float32):
    m = AutoModelForCausalLM.from_pretrained(repo, dtype=dtype).to(DEV).eval()
    for p in m.parameters():
        p.requires_grad_(False)
    return m


def n_params(m):
    return sum(p.numel() for p in m.parameters())


# ----------------------------------------------------------------------------- evaluation
@torch.inference_mode()
def ref_logprobs(model, ids, bs=6):
    out = []
    for i in range(0, ids.shape[0], bs):
        x = ids[i:i + bs].to(DEV)
        out.append(model(x).logits[:, :-1].float().log_softmax(-1))
    return torch.cat(out)


@torch.inference_mode()
def eval_lm(model, ids, ref_lp=None, bs=6, pre_batch=None, logits_fn=None):
    """Token-level CE (next token) and KL(p_ref || p_model). Returns (ce[N,L-1], kl[N,L-1] or None)."""
    ces, kls = [], []
    for i in range(0, ids.shape[0], bs):
        x = ids[i:i + bs].to(DEV)
        if pre_batch is not None:
            pre_batch(i, x.shape[0])
        lg = logits_fn(x) if logits_fn is not None else model(x).logits
        lp = lg[:, :-1].float().log_softmax(-1)
        ces.append((-lp.gather(-1, x[:, 1:, None]).squeeze(-1)).cpu())
        if ref_lp is not None:
            r = ref_lp[i:i + bs]
            kls.append((r.exp() * (r - lp)).sum(-1).cpu())
    return torch.cat(ces), (torch.cat(kls) if kls else None)


@torch.inference_mode()
def greedy_batch(models, tok, prompts, max_new=48, combine="logits"):
    """Batched greedy decoding with left padding and KV cache. `models` may be a list (logit ensemble)."""
    if not isinstance(models, (list, tuple)):
        models = [models]
    # SDPA on MPS turns fully-masked left-pad query rows into NaN that leaks through the KV cache;
    # eager attention (finite mask fill) is exact here, so switch to it for decoding only.
    impls = [m.config._attn_implementation for m in models]
    for m in models:
        m.set_attn_implementation("eager")
    try:
        return _greedy(models, tok, prompts, max_new, combine)
    finally:
        for m, im in zip(models, impls):
            m.set_attn_implementation(im)


@torch.inference_mode()
def _greedy(models, tok, prompts, max_new, combine):
    enc = tok(prompts, return_tensors="pt", padding=True)
    ids, mask = enc.input_ids.to(DEV), enc.attention_mask.to(DEV)
    pos = (mask.cumsum(-1) - 1).clamp(min=0)
    caches = [DynamicCache() for _ in models]
    cur, cur_pos, outs = ids, pos, []
    for _ in range(max_new):
        lgs = []
        for m, c in zip(models, caches):
            o = m(input_ids=cur, attention_mask=mask, position_ids=cur_pos, past_key_values=c, use_cache=True)
            lgs.append(o.logits[:, -1].float())
        if len(lgs) == 1:
            lg = lgs[0]
        elif combine == "logits":
            lg = torch.stack(lgs).mean(0)
        else:  # probability mixture
            lg = torch.logsumexp(torch.stack([l.log_softmax(-1) for l in lgs]), 0)
        nxt = lg.argmax(-1)
        outs.append(nxt)
        cur, cur_pos = nxt[:, None], cur_pos[:, -1:] + 1
        mask = torch.cat([mask, torch.ones_like(mask[:, :1])], 1)
    gen = torch.stack(outs, 1).cpu()
    return [tok.decode(g, skip_special_tokens=True) for g in gen]


def dump_json(obj, path):
    def conv(o):
        if isinstance(o, (np.floating, np.integer)):
            return o.item()
        if isinstance(o, torch.Tensor):
            return o.tolist()
        raise TypeError(type(o))
    with open(path, "w") as f:
        json.dump(obj, f, indent=1, ensure_ascii=False, default=conv)
