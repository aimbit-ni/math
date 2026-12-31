# Tundra Kernel Contracts, Counterexamples, and Numerical Stability (`TundraAudit`)

Formal specification audit of **[alesha-pro/Tundra v0.2.2](https://github.com/alesha-pro/Tundra/tree/bfecf603edcbefa83618704af5c276eb295f75c6)** at commit `bfecf603edcbefa83618704af5c276eb295f75c6` in **Lean 4 (`v4.33.1`) / Mathlib**. The library contains **776 verified proofs**, with `0 sorry`, standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), and no `native_decide` or `bv_decide`.

Lean checks arithmetic, memory layouts and state transitions under explicit hypotheses. The [simulator](sim/), [numerical experiments](bench_positional/results.txt) and [Metal and host report](METAL_AND_HOST_VERIFICATION.md) test how those models relate to implementations. In particular, the physical GPU measurements concern Metal GDN and QSA. The CUDA butterfly comparisons use a host simulator.

---

## Module Overview

| Module | Proofs | Scope |
|---|---:|---|
| [`TundraAudit/Basic.lean`](TundraAudit/Basic.lean) | 0 | Shared imports for real analysis, rounding and arithmetic |
| [`TundraAudit/BatchInvariantButterfly.lean`](TundraAudit/BatchInvariantButterfly.lean) | **60** | Commutative reductions, token ownership and shuffle counts |
| [`TundraAudit/PtxButterflyBridge.lean`](TundraAudit/PtxButterflyBridge.lean) | **40** | XOR partners, active masks, reduction trees, partial tiles and barriers |
| [`TundraAudit/PastreeSpeculation.lean`](TundraAudit/PastreeSpeculation.lean) | **159** | Ancestry, keyed sampling, radix order and speculative rejection |
| [`TundraAudit/ReasoningControlGate.lean`](TundraAudit/ReasoningControlGate.lean) | **91** | Dialect-specific exits, scale ramps, deadlines and tree snapshots |
| [`TundraAudit/LoRARoutedMoE.lean`](TundraAudit/LoRARoutedMoE.lean) | **89** | Routed SwiGLU, sparse LoRA compaction and loop coverage |
| [`TundraAudit/QuantAndTieredCache.lean`](TundraAudit/QuantAndTieredCache.lean) | **89** | Q4_K packing, integer dot products and second-chance eviction |
| [`TundraAudit/ModularContracts.lean`](TundraAudit/ModularContracts.lean) | **127** | GGUF v3, control vectors, hooks, parallel groups and sharding |
| [`TundraAudit/PositionalAndBitExact.lean`](TundraAudit/PositionalAndBitExact.lean) | **61** | RoPE, BF16 and logit perturbations, including 16 private helpers |
| [`TundraAudit/GatedDeltaNetAndQSA.lean`](TundraAudit/GatedDeltaNetAndQSA.lean) | **30** | Recurrent stability, prefix commits, TF32 residuals and ranking margins |
| [`TundraAudit/TileCertBitVec.lean`](TundraAudit/TileCertBitVec.lean) | **30** | Bank permutations, alignment, NaN classes and modular turn arithmetic |
| **Total** | **776** | **760 public declarations and 16 private helpers** |

The table counts source theorems and lemmas. [`Axioms.lean`](Axioms.lean) checks **768 exported theorems** exactly once each. These comprise the 760 public source proofs and eight generated proof projections, seven from `Plan` and `DepthOrder` and one from `VramHotCache`. The [environment audit](../../scripts/verify_all.sh) also checks private and compiler-generated constants for forbidden dependencies.

---

## Key Mathematical & Systems Findings

### 1. Routed-expert LoRA exceeds signed 32-bit indexing

The flattened activation range in `lora_gpu.cu` can exceed `INT32_MAX` within the supported 3D MoE geometry. For 131,072 rows of width 16,384 the exclusive end is exactly $2^{31}$. Glimmer reaches 2,147,558,400 at 107,550 rows of width 19,968. Even when the product fits, adding 255 for launch rounding can overflow (`routed_activation_add255_boundary_overflow`).

Widening before multiplication keeps the endpoints, rounding addition and grid stride in 64 bits. Only the capped block count needs narrowing. In `routed_swiglu_int64_exactly_once`, division and remainder recover the unique iteration and thread for every in-range offset. This bijection supplies the coverage argument independently of signed overflow behavior in C++.

### 2. GGUF control-vector compatibility and header arithmetic

The baseline `gguf_module_manifest.cpp` and `additive_cvec.hpp` disagree on four of ten [GGUF fixtures](sim/test_cpu_contracts.cpp). The manifest misses a valid `direction_bf16.<layer>` bank, yet accepts layer `0`, a leading zero as in `direction.01`, and a two-dimensional additive tensor that the loader rejects. Lean proves the alias and layer-zero counterexamples and the repaired type and layer predicate for canonical one-dimensional entries (`unified_cvec_schema_sound`). The host tests exercise spelling and rank on actual files.

Let $L$ be the bytes remaining after the header. With only the separate guards $14k\le L$ and $25t\le L$, the first possible unsigned 64-bit wrap of $14k+25t$ occurs at **$L=2^{63}+17$**. Taking both floor quotients witnesses the threshold (`header_wrap_threshold`). The manifest's additional count limits bound the expression by 27,131,904 (`manifest_limits_safe`). The threshold thus describes the weaker guard in isolation.

### 3. TF32 exceptional values and TileCert

Clearing the low 13 bits in `tf32_hi_host` in `tilecert_shq8_test.cpp` converts **16,382 FP32 NaNs to signed infinities**, comprising 8,191 payloads per sign. The class mismatch matters when comparing with PTX `cvt.rna.tf32.f32`. Setting the quiet bit on the NaN branch preserves the class (`host_nan_collapse`, `collapsed_count`, `quiet_class`). No particular PTX payload is assumed.

The `STRATA_TILECERT_QSA` contracts describe phases of a 32-bank memory model.

| Case | Baseline | Certified change |
|---|---|---|
| TC-1, `STS.128` | Lanes four apart issue distinct words 32 words apart, a two-way conflict. | Rotating the order of the two stores gives a quarter-warp bijection onto all 32 banks while preserving addresses and payloads (`sk_bank_permutation`, `unchanged_writes`). |
| TC-2, `STS.64` | At stride 33, lanes 3, 10, 17 and 24 give a four-way conflict. | At stride 40, each half-warp phase hits every bank once. The 10,240-byte layout fits inside the 16,384-byte union, requiring **0 additional bytes** of shared memory (`red_bank_permutation`, `red_layout`). |
| TC-3, row alignment | For a stride congruent to 2 modulo 4 floats, all odd rows need a two-float scalar peel, or 50% of 256 rows. | Rounding the stride up to a multiple of four gives 16-byte alignment and zero peel. Padding costs 2 KiB in this case, under the signed no-overflow condition (`stock_peel`, `every_row_aligned`, `align_two_kib`). |

### 4. Gated DeltaNet stability, speculative state and QSA

For `fused_gdn` with $s=\lVert y\rVert^2$ and $\varepsilon>0$, normalization by `rsqrt(ss + eps)` gives $\lVert k\rVert^2=s/(s+\varepsilon)<1$. The Householder-type map $u\mapsto u-\beta\langle k,u\rangle k$ is non-expansive for $\lVert k\rVert\le1$ and $0\le\beta\le2$. With a shared write, `ssm_a < 0` gives gain $0<g<1$ and strict contraction of distinct columns in real arithmetic. For `ssm_a >= 0`, a zero key and unit local disturbance give divergent witnesses $n$ and $2^n-1$ at gains one and two.

With a fixed gain, shared keys, coefficients and writes, and local error at most $\delta$, `quantized_drift` bounds the state distance by

$$
D_n \le g^n D_0 + \frac{\delta(1-g^n)}{1-g}.
$$

Equal initial states give **$D_n\le\delta/(1-g)$** at 248,000 tokens and every larger finite horizon, uniformly as $n\to\infty$. Applying the estimate to a device requires a justified error budget and control of the gain near one.

For a deterministic step on joint state and convolution history, `verify_prefix`, `partial_commit` and `full_commit` identify the output stream with the serial prefix folds. Verify retains the starting state. Commit stores the selected prefix. In `gdn.metal`, mode 1 selects the full window. Any set bit above bit 7 selects the low eight bits as the commit index. Zero or an out-of-range index skips the store.

Under the relative rounding hypotheses for both planes, `tf32_two_plane` bounds reconstruction error by $2^{-22}$ relative to the input, hence within the $2^{-21}$ budget. Three products omit exactly the low-low term. Separately, `topK_stable` preserves a top-$k$ cut if every crossing gap exceeds $2\varepsilon$ for absolute score errors at most $\varepsilon$. Equality permits a tie. A smaller gap permits reversal. The operand bound alone does not bound accumulation error.

### 5. Batch-invariant butterfly reductions

The `s26_tsum` model preserves the reduction tree up to swaps of sibling operands. Commutativity suffices even for a non-associative operation. At $P=16$, `moves_sixteen` reduces the shuffle count from **80 to 16**, a factor of five in the instruction count.

The [`ptx-sim` suite](sim/README.md) runs 720 batch grids with 3,773,440 participating lane shuffles including solo references. All **7,480 of 7,480** batch tile sums matched both solo and scalar results bit for bit. All **31 of 31** negative controls detected an inactive shuffle source. The eight-row dispatcher tests the sliced schedule. Physical CUDA timing and instruction selection remain open.

### 6. PASTree-16 and the proposal-law boundary

Valid ancestry masks define a partial order by reflexivity, causality and transitivity. For a common history, seed, absolute position and deterministic tie rule, `gumbel_trajectory` equates tree and serial trajectories. The model treats the Philox-to-Gumbel transform as a shared function.

For nonnegative FP32 weights through one, the 30-bit radix key preserves and reflects exponent-significand order (`word_order`, `radix_high_bits`). For representable `top_p` below one and $V\le2^{26}$, the gap to one is at least $2^{-24}$, whereas $V\,2^{-53}\le2^{-27}$. The latter is the modeled accumulation budget.

The SpecInfer residual telescopes across any list of $k$ siblings when the acceptance calculation uses the actual proposal law (`specinfer_list_telescopes`). At `top_p = 0.7`, take raw proposal $(3/4,1/4,0)$ and target $(1/4,1/2,1/4)$. If `prepare_rows` re-truncates the raw proposal, its second token receives zero mass. Given siblings 0 then 1, every first uniform in $[1/3,1)$ leads to an invalid second proposal, a **conditional abort interval of length $2/3$**. Retaining the raw proposal and filtering the target avoids that failure (`top_p_draft_truncation_bug_and_fix`).

### 7. Long-context RoPE, BF16 and a pre-head KL certificate

[Host measurements](bench_positional/results.txt) use a 113-bit reference. At position 248,000 with Glimmer base 500,000 and 128 rotary channels, the FP32 reciprocal path reached **0.0180514 rad** maximum phase error and **749,346 ULP** maximum coefficient error. Modular Q64 turns reduced those maxima to **3.86669e-8 rad** and **1 ULP**. At 10,000,000 the respective phase errors were 0.623039 and 5.67693e-8 rad. The step tables occupy 256 or 512 bytes for 64 or 128 rotary channels. Lean proves modular addition and quarter-turn folding. The one-ULP observation concerns sampled host positions.

An exhaustive comparison of all $2^{32}$ FP32 words found 2,139,062,400 disagreements among 4,278,190,080 finite inputs between raw BF16 truncation and round-to-nearest, ties-to-even (RNE). The fraction is exactly **65,535 / 131,072**. Under uniform discarded bits, measured mean squared errors in squared BF16 steps were 0.333325704 and 0.08333333337 respectively, **approximately fourfold**. Raw truncation also maps **131,070 NaNs to signed infinities**. The Lean proofs characterize both offending intervals, the rounding period and the signed error sums.

For a common softmax support, let $d$ denote the perturbed logits minus the original logits after temperature scaling. If $p$ is the original law, then $q_i=p_i e^{d_i}/\sum_j p_j e^{d_j}$. For $-\varepsilon\le m\le d_i\le M\le\varepsilon$, centering the log moment under $p$ gives

$$
\mathrm{KL}(p\Vert q)
= \log \mathbb{E}_p[e^d]-\mathbb{E}_p[d]
\le \min\left(M-m,\frac{(M-m)^2}{8}\right)
\le \min\left(2\varepsilon,\frac{\varepsilon^2}{2}\right).
$$

The linear bound follows from `finite_kld` and the quadratic bound from the centered Hoeffding estimate `centered_kl`. For a shared linear head, `hidden_to_logit` bounds each projected perturbation by the row's 1-norm times the hidden-state infinity norm. A numerical certificate must also cover projection and quantization errors.

### 8. Control flow, quantization and cache safety

The reasoning-gate proofs cover four exit dialects and equate tree snapshots with serial state along the same path. The Q4_K proofs recover packed fields in both directions and bound the modeled `dp4a` sum. The second-chance scan protects pinned and current-batch slots and finds a victim exactly when an eligible slot exists (`victim_succeeds_iff_available_slot`).

---

## Verification

Run the following commands from the repository root with the pinned Lean toolchain. The host suite requires Clang, C++17, POSIX and UBSan. Install Boost.Multiprecision headers for the 113-bit reference. Without them the benchmark uses platform `long double` and reports its precision.

```bash
lake exe cache get
lake build TundraAudit
bash scripts/verify_all.sh entries/tundra-kernel-contracts
make -C entries/tundra-kernel-contracts/sim test
make -C entries/tundra-kernel-contracts/sim clean
cd entries/tundra-kernel-contracts
./bench_positional/run.sh
```

The benchmark replaces `bench_positional/results.txt`. See the [simulator guide](sim/README.md) for CUDA syntax and hardware targets. The vendored [Tundra](sim/include/tundra/LICENSE) and [ptx-sim](sim/include/ptx_sim/LICENSE) components retain their MIT notices.

## Open Directions

- Measure the butterfly and TileCert schedules on NVIDIA hardware. Compare compiled store widths, bank-conflict counters and ULP histograms against the phase model.
- Bound the time-varying gate and local rounding error in GDN. Test the resulting drift estimate and pre-head KL certificate on matched model traces with identical weights and token histories.

## Citation

```bibtex
@misc{ioannidis2026tundrakernelcontracts,
  author       = {Ioannidis, Nikolaos},
  title        = {Tundra Kernel Contracts, Counterexamples, and Numerical Stability in {Lean 4}},
  year         = {2026},
  howpublished = {\url{https://github.com/aimbit-ni/math/tree/main/entries/tundra-kernel-contracts}}
}
```
