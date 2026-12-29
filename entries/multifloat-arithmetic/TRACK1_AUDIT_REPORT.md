# MultiFloat Track 1 Audit: Specification & Kernel Arithmetic

Zenodo 25727245 · `mf.pdf` §§3.2, 4, 5 and 6 · upstream source tree `src/mf`

## Main finding — the static shift can wrap before saturation

The two-pass knee rule is exact when both integer rounds are exact. There is a separate **zero instead of saturation** defect in the unsigned arithmetic of `bsmf/mf16.hpp`, in the `0 < s < 64` branch of `rshift_nearest`. The guard checks whether the floor quotient fits in 64 bits. When that quotient is already `UINT64_MAX`, the next increment can wrap before the comparison with the cap.

`MfAudit.Kernel.shiftOverflow` proves a witness using the source branch's unsigned arithmetic modulo 2⁶⁴. Take `Acc = 140737521909768`, `Q = 1`, `mt = 16777212`, `E = −7`. Then `n = 2⁷¹ − 32`. The high-word guard passes, the quotient is 2⁶⁴ − 1 and the remainder is 96 out of 128. Since 96 > 64, the increment yields zero. The first pass then skips the upper grid and returns index **0**. Exact RN-TZ gives **32767**. (At `E = −6` on the same `n`, the second-pass `rshift_nearest` wraps in the upper-grid branch and returns **8704** instead of **32767**; the pre-increment cap guard below fixes both passes.)

One row realizing the integer factors uses 18 activation blocks of 32, MF6 weights, block size 16, table parameter 32 and row code 1. Set all signs positive and all activation mantissas to 8. In the first 16 blocks use weight index 26, activation index 100, T = 256 and exponent 15. In each remaining block use one unit product and zero-fill the others. Use (T, exponent) = (256, 14) and (1, 0), respectively. The resulting accumulator is 8·(2⁴⁴ + 2²² + 1). The T values follow from entries 0 and 15. A tensor scale of 16777212·2⁻²⁴ with kx − ko = 17 gives the stated exponent. Lean checks the factor arithmetic and shift branch. The construction uses admissible stored codes and scales. It makes no claim about how often an encoder emits this row.

**Independent source check.** Apple Clang 21.0.0, using C++17 and `-O3 -S -emit-llvm` on constant calls to the original header, produced zero for the same witness. With E = −7 it returned 32767, 0, 0 and 32767 at 2⁷¹ minus 64, 63, 1 and 0, respectively. It also reproduced the four knee cases and both scale mutations below. These are compiler constant-folding checks, without a GPU run.

**Suggested fix** — return the cap when `q >= cap` before executing `q += up` (implemented in [`sm80_mma/mf16_fixed.hpp`](sm80_mma/mf16_fixed.hpp)). Include the witness in static-output regression tests.

## Grid and exact arithmetic

`MfAudit.Grid` defines the range base as R times the prefix sum and decodes the quotient and remainder directly. `nodeStep`, `nodeStrict`, `codeUnique` and `lastNode` prove the consecutive difference, strict monotonicity, uniqueness including sign away from zero, and Kmax = R·ΣD − D[H−1]. The step function extends the finite table with positive values. Valid indices use only the table prefix.

`uPrefix` and `uClosed` give K = m + max(0, m − R(⌊H/2⌋ + 1)). `tableOne` verifies the four knees 2^(w−2) + R and maxima R(3H/2 − 1) − 2. `narrow` shifts **at** the even knee as well as above it. This matters at MF4 index 6. `maxima` and the table witnesses establish the exact factors, which fit signed 8 bits through MF8 and signed 16 bits for MF16.

| Profile | Kmax | max abs(z) | Signed bits at 4096 | int32 Nmax | int64 Nmax |
|---|---:|---:|---:|---:|---:|
| MF4-U | 8 | 5 | 20 | 33,554,431 | 144,115,188,075,855,871 |
| MF6-U | 42 | 21 | 24 | 1,217,394 | 5,228,668,955,133,092 |
| MF8-U | 182 | 91 | 29 | 64,831 | 278,449,826,013,004 |
| MF16-U | 48,126 | 24,063 | 45 | 0 | 3,982,265,335 |

`productEnvelope` bounds a signed product by Kmax². `accumulatorEnvelope` bounds the absolute sum of N signed contributions by N times a common magnitude bound, including any per-term scales. `tableTwo` checks both sides of each capacity boundary against N·Kmax². All-positive top-node products attain it. A single MF16 product can be 2,316,111,876 > 2,147,483,647. Table 2 is correct. The prose "4 · 10⁹" is approximate and would be unsafe as a literal guarantee.

For BSMF the envelope is A = N·Kmax·182·256·15·2¹⁵, with P = A·753656·(2²⁴−1). `tableFour` and `cudaWidths` check both the upper power of two and failure of the next smaller width. Each factor can attain its maximum with aligned signs.

| Weights | Signed P bits at 4096 | Tight A exponent at 65536 | Tight P exponent at 65536 |
|---|---:|---:|---:|
| BSMF4 | 94 | 54 | 97 |
| BSMF6 | 97 | 56 | 100 |
| BSMF8 | 99 | 58 | 102 |

An exponent b means magnitude < 2ᵇ. The CUDA comment's 58 and 102 are tight across all three widths. For the MF4/MF6 paths alone, 56 and 100 suffice. Table 4's signed widths are exact.

## Row scales and reproducibility

`rowEndpoints`, `rowBounds` and `rowSharp` cover the CPU lattice with steps 2^⌊max(g−1,0)/2⌋. Q[0..23] is the identity and Q[255] = 753656. Over all adjacent pairs with Q[i] ≥ 16, the exact relative steps range from **2048/63487** (3.225857%, i = 247, 507896 → 524280) to **1/12** (8.333333…%, i = 24, 24 → 26). The paper's 3.2% lower bound holds. Its 8.3% is rounded to one decimal place and fails as a literal upper bound.

`reproducible` compares arbitrary lists of tiles of signed integer contributions. Whenever the flattened lists are permutations, applying any deterministic conversion to the sum of tile sums gives identical outputs. This permits empty tiles, permutations and repeated regrouping. It assumes exact intermediate arithmetic. `reassociationFails` models binary32 nearest-even on integer inputs of magnitude at most 2²⁵. The two associations of (2²⁴, 1, −2²⁴) give 0 and 1.

## Kernel arithmetic

- **RN-TZ.** `integerCuts`, `kneeCut` and `nearest16` use u = ⌈2x⌉ for rational magnitudes. The two passes give ⌊u/2⌋ and ⌊(u+1)/4⌋. Both use the original input. For every j < 32767 the output exceeds j exactly when 2x exceeds K(j) + K(j+1). The strict comparison selects the lower node on ties. The four test inputs 17408.5, 17408.75, 17409 and 17409.5 give indices 17408, 17408, 17408 and 17409.
- **Reciprocal division.** `barrett` proves floor(a·⌈2²⁵/μ⌉/2²⁵) = floor(a/μ) for every natural a < 2²¹ and every μ from 8 through 15.
- **Remainder test.** With t = 2r₁ − μ, the strict half comparison reduces to t·2ˢ + 2·low > 0. For μ > 0 and 0 ≤ low < 2ˢ, `fractionTest` proves equivalence to the exact rational comparison (r₁ + low/2ˢ)/μ > 1/2. `halfTest` gives the three source cases. Round up for positive t, for zero t with nonzero low, or for t = −1 with s > 0 and low > 2^(s−1). `noCarry` excludes every t ≤ −2. The reciprocal proof covers the path below the early saturation guard.
- **Cap comment.** The `rdiv_nearest` guard tests the pre-division integer a against 2²¹. Its comment implies a cap for all results ≥ 2²¹/15. Clang gives `rdiv_nearest(1120000, 0, 8) = 140000`, above that threshold and below the cap. The final index still saturates to 32767.
- **Dynamic scale.** `need` is the specification in integer units C = ⌈P·2^(E+3)⌉. `scaleMono` and `peakFits` cover arbitrary natural peaks and integer exponents. The byte capacity is (8 + c mod 8)·48126·2^⌊c/8⌋. Byte 127 can denote either a fitting top scale or saturation.
- **Implementation path.** `kernelMono` and `kernelNoClip` prove the same two properties directly for the normal `choose` algorithm. It estimates the exponent from the bit length, compares to 721890·2ˣ, then applies two ceiling divisions and packs the byte. Natural subtraction implements both lower clamps. `kernelExamples` checks zero, demands 385009 and 721890, and saturation at 2³⁵. The model uses an exact rational ceiling for C. It abstracts the 128-bit extraction and early exits. The two sets of proofs establish monotonicity and coverage separately, without asserting equality of the two byte functions.
- **Mutations.** At demand 721890, A_GT changes byte 7 to 8 despite equality at byte 7. This violates minimality. In fact, `gtFits` proves for all C that A_GT cannot cause clipping while its byte is below 127. At 385009, A_MU returns byte 0 with capacity 385008 instead of byte 1. Both demands are realized directly with E = −3 and P = C. For D16, 32 products of 8 and 182 give plane sums 0 and 23296. Narrowing the merged 46592 gives −18944.
- **GPU lanes.** `splitExact` verifies both signs of all 128 MF8 magnitudes. The host's `split_k` in `bsmf/cuda/bsmf.cuh` uses (k, 0) for |k| ≤ 127 and (0, k/2) otherwise. Plane magnitudes are bounded by 127 and 91. Every reachable magnitude above 127 is even, so signed division is exact. Odd values such as 129 are outside the lattice. `splitUnique` requires the inactive-plane convention because the equation alone has multiple solutions. `swar6` proves the single-byte threshold and decode for all 32 magnitudes, including the no-carry bound on m + 108.

## Verification and scope

Lean 4 (`v4.33.1`) verifies **68 proofs in [`MfAudit/Spec.lean`](MfAudit/Spec.lean) and 155 in [`MfAudit/KernelVerify.lean`](MfAudit/KernelVerify.lean)** using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and no compiler-trust decision procedures (`native_decide` / `bv_decide`).

The audit models the stated arithmetic and individual kernel branches. It does not certify full C++/CUDA compilation, host memory management, or hardware execution on a physical GPU.
