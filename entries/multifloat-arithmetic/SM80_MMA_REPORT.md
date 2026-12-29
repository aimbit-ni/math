# Ampere (`sm_80`) BSMF GEMM Kernel & Formal Fragment/Swizzle Audit

**13,260 simulator runs passed with zero mismatches and zero modeled `ldmatrix` bank conflicts** (tested via [`aimbit-ni/ptx-sim`](https://github.com/aimbit-ni/ptx-sim)). The Track-1 witness (`n = 2^71 - 32`) produced code `0` at `E = -7` (and `8704` at `E = -6` in the second pass) on upstream `bsmf/mf16.hpp`, and saturation `32767` in both cases after the one-line guard in [`sm80_mma/mf16_fixed.hpp`](sm80_mma/mf16_fixed.hpp).

## Kernel and integration

[`sm80_mma/bsmf_sm80_mma.cuh`](sm80_mma/bsmf_sm80_mma.cuh) assigns two warps to a `32 × 8` output tile. It overlaps the next packed weight and activation copies with the current tile using two shared-memory stages (`cp.async`). `MF6` reads an aligned window around each 24-byte tile. The XOR layout swaps halves on rows 4–7 of each eight-row group. Each warp consumes all 32 `K` positions with two `mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32` instructions for `B = 32` or four for `B = 8` and `16` (splitting preweighted values into balanced radix-128 planes). The epilogue reduces scale requirements across both warps and writes the padded `MF16-A` layout.

Include `bsmf_sm80_mma.cuh` **before** upstream BSMF headers so the patched `MF16` definitions win their shared include guard. Call `bsmf::sm80::run_gemm<W,B>(args, N, stream)` on CUDA or pass a `ptx_sim::Simulator&` as the last argument under `-DPTX_SIM`.

## Simulator validation (`aimbit-ni/ptx-sim`)

| Kernel suite measurement | Result |
| --- | ---: |
| Exact 128-bit output comparisons | 25,958,988 |
| CTAs | 144,672 |
| Warp MMA instructions | 10,216,704 |
| Warp matrix loads (`ldmatrix`) | 11,238,208 |
| Matrix-load bank conflicts | 0 |
| Failures | 0 |

The Cartesian sweep covered `M, N, K` tile combinations, six `(W, B)` pairs, four input/output modes, saturation boundaries, random signs, output exponents `-9..9`, and short static `K` tails against unmodified upstream `gemm_ref`.

## Lean 4 verification (`MfAudit/MmaKernel.lean`)

[`MfAudit/MmaKernel.lean`](MfAudit/MmaKernel.lean) (**26 proofs**, standard Lean axioms only) formally proves:
- exact signed radix-128 plane decomposition and recombination identity,
- per-operand and product magnitude bounds,
- 32-term `s32` accumulation bounds (`341,376` and `939,294,720 < 2^31`),
- 32-bank conflict-free XOR swizzle separation across every eight-row `ldmatrix` group and fixed half,
- in-bounds injectivity and matching slot/tile cardinalities (`512`, `256`, `128`) for the `A`, `B`, and `C/D` PTX Tensor Core register-fragment maps.
