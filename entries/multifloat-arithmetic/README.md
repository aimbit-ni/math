# MultiFloat Specification Audit, Bug Discovery, and Tensor Core Theory (`MfAudit`)

Formal specification audit, bug discovery, and 5-bit / `FP8` / `sm_80` Tensor Core extensions for **[Zenodo 25727245](https://zenodo.org/records/25727245)** (*MultiFloat: Piecewise-Uniform Number Formats for Low-Precision Inference*), formalized in **Lean 4 (`v4.33.1`) / Mathlib** (**364 verified proofs**, `0 sorry`, standard Lean axioms only, no `native_decide` or `bv_decide`).

---

## Module Overview

| Module | Proofs | Scope |
|---|---:|---|
| [`MfAudit/Basic.lean`](MfAudit/Basic.lean) | — | Core `MfParams` lattice parameters and piecewise-uniform `decodeU` |
| [`MfAudit/Spec.lean`](MfAudit/Spec.lean) | **68** | Proposition 1 (profiles `Q` & `U` for positive `R, H` and positive step extensions), narrow multipliers, Tables 1/2 and final signed widths of Table 4, row-scale lattice `Q[ρ]`, exact-integer tile-order reproducibility |
| [`MfAudit/KernelVerify.lean`](MfAudit/KernelVerify.lean) | **156** | Rational midpoint & abstract two-pass knee rounding (`MF16-U`), **64-bit unsigned wraparound defect in `rshift_nearest`**, Barrett division `rdiv_nearest`, `MF16-A` dynamic scale selection, 3 kernel mutations, GPU 2-plane `dp4a` split, and single-byte SWAR `decode6` arithmetic |
| [`MfAudit/DiscoveryMF5.lean`](MfAudit/DiscoveryMF5.lean) | **60** | 5-bit scale mantissa (`S_min = 26` sharp threshold over `0 ≤ a < 2^21`), complete classification of all four even `MF5-U` grids, `Int16` `XMAD` phase boundary `B · Kmax ≤ 258` (`260` on attainable `MF8-U` inputs) |
| [`MfAudit/TensorCoreFP8.lean`](MfAudit/TensorCoreFP8.lean) | **54** | Constructive nonnegative 2-tile `FP8 E4M3` byte split, sharp consecutive-integer (`N · K_a · K_b ≤ 2^24`) 4-pass `FP32` cutoff (`N = 506` for `MF8 × MF8`), rational cubic-mixture crossover `(1,1,1,2)` vs. `(1,1,2,2)` |
| [`MfAudit/MmaKernel.lean`](MfAudit/MmaKernel.lean) | **26** | Balanced radix-128 decomposition (`B ∈ {8, 16}` on `m16n8k32`), `s32` accumulation envelopes, 32-bank conflict-free XOR swizzle separation per 8-row group, and in-bounds injectivity of the `A`, `B`, `C/D` PTX fragment maps |
| **Total** | **364** | `0 sorry`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only (`364/364` checked in [`Axioms.lean`](Axioms.lean)) |

Companion reports and Ampere (`sm_80`) kernel artifacts:
- [`TRACK1_AUDIT_REPORT.md`](TRACK1_AUDIT_REPORT.md) — specification audit and C++/CUDA kernel verification
- [`TRACK2_DISCOVERY_REPORT.md`](TRACK2_DISCOVERY_REPORT.md) — `MF5`/`BSMF5` synthesis, `FP8`/`FP32` Tensor Core bounds, and quantization crossover
- [`SM80_MMA_REPORT.md`](SM80_MMA_REPORT.md) & [`sm80_mma/`](sm80_mma/) — Ampere (`sm_80+`) `mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32` + `cp.async` + `ldmatrix` kernel and one-line `mf16_fixed.hpp` patch (`13,260` simulator runs / `25,958,988` exact 128-bit output comparisons checked via [`aimbit-ni/ptx-sim`](https://github.com/aimbit-ni/ptx-sim) with `0` mismatches and `0` modeled `ldmatrix` bank conflicts; `sm80_mma/` is distributed under **Apache-2.0**, retaining upstream [`LICENSE-APACHE`](sm80_mma/LICENSE-APACHE) and [`NOTICE`](sm80_mma/NOTICE))

---

## Key Mathematical & Systems Findings

1. **64-bit unsigned wraparound bug in `bsmf/mf16.hpp` (`rshift_nearest`) (`MfAudit.Kernel.shiftOverflow`):**
   In the `0 < s < 64` branch, `if ((s > 0) && (hi >> s)) return cap;` only checks whether the floor quotient `q = ⌊n / 2^s⌋` fits in 64 bits. When `q = 2^64 - 1` (`UINT64_MAX`) and `up = 1`, `q += up` wraps modulo `2^64` to **`0`** instead of returning `rshift_nearest`'s cap `2^40`. For an attainable `BSMF6 × MF8-A` row witness (`Acc = 140737521909768`, `Q = 1`, `mt = 16777212`, `n = 2^71 - 32`), `round_mf16` consequently returns **`0` at `E = -7`** (and **`8704` at `E = -6`**, where the first pass saturates while the second pass wraps to `0` and adds `8704`) **instead of the saturation code `32767`**. Fixed in [`sm80_mma/mf16_fixed.hpp`](sm80_mma/mf16_fixed.hpp) by guarding `if (q >= cap) return cap;` prior to `q += up` across valid signed-magnitude `i128` inputs.
2. **Exactness of abstract two-pass knee rounding (`m0 = 17408`, `nearest16`):**
   When both integer rounding passes execute exact integer arithmetic without wraparound and valid exponent shifts, the abstract two-pass `kneeRound` rule matches single-pass round-to-nearest ties-toward-zero (RN-TZ) on the `MF16-U` lattice for every nonnegative rational magnitude (including `17408.5`, `17408.75`, `17409`, `17409.5`).
3. **Sharp bounds on row-scale spacing `Q[ρ]` (`rowBounds`, `rowSharp`):**
   Across all adjacent pairs with `Q[ρ] ≥ 16`, the exact relative step lies between **`2048 / 63487` (`3.225857%`)** at `ρ = 247` (`507896 → 524280`) and **`1 / 12` (`8.333333…%`)** at `ρ = 24` (`24 → 26`); the paper's stated `8.3%` is rounded to one decimal place and fails as a literal upper bound (`≤ 0.083`).
4. **5-bit scale mantissa (`μ ∈ [16..31]`): `S = 25` fails, `S_min = 26` is sharp (`bad25`, `allSmallerFail`, `exact26`):**
   A single counterexample (`μ = 21`, `a = 2,097,143 < 2^21`) refutes Barrett reciprocal division for **every** shift `S ∈ [0..25]`. At `S = 26`, `⌊a · ⌈2^26 / μ⌉ / 2^26⌋ = ⌊a / μ⌋` holds for all natural `0 ≤ a < 2^21` and `μ ∈ [16..31]` while staying inside a `32 × 32 → 64`-bit multiply (`< 2^43`).
5. **Optimal `MF5-U` grid (`H = 2, R = 8`) & two implicit hypotheses (`DiscoveryMF5.lean`):**
   Among all four even factorizations `H · R = 16` (`R ∈ {1, 2, 4, 8}`), **`H = 2, R = 8`** uniquely minimizes both worst-case error (`1/30`) and uniform MSE (`1/2700`), and is the **only** `MF5-U` grid admissible on a proposed 16-bit `XMAD` weighting path at block size `B = 16` (`B · Kmax ≤ 258`, or `≤ 260` on attainable `MF8-U` low-plane values `≤ 126`). At `H = 2, R = 8`, the knee `m0 = 16` exceeds the final index `15`, so `Kmax = 15` (`R(3H/2 - 1) - 2` predicts `14` and requires `H ≥ 4`); at `R = 1` (`m0 = 9`), the knee is odd (`oddTail` proves `11` and `21`), so the `s = 1` halving rule requires an even knee (even `R` among these four grids).
6. **`Int16` overflow of `(1, 1, 2, 2)` at `B = 32` & rational cubic-mixture crossover (`TensorCoreFP8.lean`):**
   The alternate `MF4` table `(1, 1, 2, 2)` (`Kmax = 10`) fits `int16_t` at `B ∈ {8, 16}` but **overflows signed 16-bit weighting at `B = 32`** (`32 · 10 · 126 = 40,320 > 32,767`), whereas `MF4-U` `(1, 1, 1, 2)` (`32,256`) stays below `32,767`. For rational `α` (representing a convex mixture `p_α(x) = (1 - α) + 4α(1 - x)^3` on `[0, 1]` when `0 ≤ α ≤ 1`), `(1, 1, 2, 2)` achieves lower Voronoi-cell MSE than `(1, 1, 1, 2)` if and only if **`α > 128000 / 513911 ≈ 0.24907`** (`crossover`, `tie`).
7. **Constructive `FP8 E4M3` two-tile decomposition & 4-pass `FP32` `2^24` cutoff (`N = 506`):**
   Every byte `n ∈ [0..255]` splits nonnegatively into two exact `E4M3FN` integers `16⌊n/16⌋ + (n mod 16)`. Nonnegative splitting preserves the sharp consecutive-integer `FP32` sufficient-condition cutoff `N · K_a · K_b ≤ 2^24` (**`N = 506`** for 4-pass `MF8 × MF8`, **`6,145`** for `MF5 × MF8`) across all partial sums under arbitrary summation order (`fourPass506`), whereas subtractive splits (`15 = 16 - 1`) inflate absolute product mass (`289 > 225`, `cancellationCost`).

---

## Verification

From the repository root:

```bash
lake exe cache get
lake build MfAudit
lake env lean -DElab.async=false -E hasSorry entries/multifloat-arithmetic/Axioms.lean

# Optional C++17 PTX simulator suite (requires local checkouts of aimbit-ni/ptx-sim and Zenodo 25727245 src/mf):
make -C entries/multifloat-arithmetic/sm80_mma test \
  PTX_SIM_DIR=/path/to/ptx-sim/include MULTIFLOAT_SRC=/path/to/zenodo-25727245/src/mf
```

## Open Directions

- **End-to-end 5-bit `MF16-A` rounded epilogue:** Extend the 5-bit Barrett quotient proof (`S_min = 26`, `DiscoveryMF5.lean`) to a full two-pass rounded dynamic-scale epilogue (`mf16a_need` + `round_mf16`) with exact saturation-boundary equivalence.
- **Packed 5-bit bitstream extraction & sub-byte Tensor Core paths:** Formalize bit-level lane unpacking from packed 5-bit weight streams and extend the two-tile nonnegative `FP8` decomposition (`TensorCoreFP8.lean`) to block-scaled `FP4` (`E2M1`) accumulation regimes.

## Citation

```bibtex
@misc{ioannidis2026multifloatarithmetic,
  author       = {Ioannidis, Nikolaos},
  title        = {Formal Specification Audit, Bug Discovery, and Tensor Core Theory for {MultiFloat} in {Lean 4}},
  year         = {2026},
  howpublished = {\url{https://github.com/aimbit-ni/math/tree/main/entries/multifloat-arithmetic}}
}
```
