# Track 2 · Five-Bit MultiFloat and Exact Matrix Products

**Design decision.** For peak-normalized uniform magnitudes, choose the 5-bit sign-magnitude grid with `H = 2, R = 8`. It minimizes both maximum error and uniform MSE among the four even splits. It is the only one of the four that can use the two-plane 16-bit weighting path at block length 16. At length 8 all four fit. At length 32 none do.

This is a mathematical extension of [MultiFloat (Zenodo 25727245)](https://zenodo.org/records/25727245). The Lean modules are [`MfAudit/DiscoveryMF5.lean`](MfAudit/DiscoveryMF5.lean) (**60 proofs**) and [`MfAudit/TensorCoreFP8.lean`](MfAudit/TensorCoreFP8.lean) (**54 proofs**).

## 1. One extra mantissa bit requires one extra reciprocal bit

For the quotient step of `rdiv_nearest` (`bsmf/mf16.hpp`), let `D = 2^S`, `g = ceil(D/μ)` and `q̂ = floor(ag/D)`. The original kernel uses 25 bits with μ from 8 through 15. For μ from 16 through 31 and natural inputs `0 ≤ a < 2²¹`, **the minimum shift is 26**.

* At μ = 21 and a = 2,097,143, the multiplier at shift 25 is 1,597,831. The approximate quotient is 99,864 and the correct quotient is 99,863. The very same input refutes every shift from 0 to 25 (`bad25`, `allSmallerFail`).
* At shift 26, write `a = qμ + r` and `gμ = D + e`. Then `0 ≤ e < μ` and `ae < D`. Since `r ≤ μ − 1`, the residual `rD + ae` is strictly below `μD`. The two bounds on the scaled product give the exact floor quotient (`reciprocalBounds`, `productLo`, `productHi`, `exact26`).
* The multiplier is at most 2²² and the product is below 2⁴³ (`widths`). Both factors fit unsigned 32-bit words. A widening multiply and right shift suffice once the 16 multipliers have been tabulated.

A proposed scale byte uses `16x + i`, with x and i from 0 through 15, and represents `(16+i) 2^x / 16`. The maximum adjacent step relative to the lower scale, including the transition to the next binade, falls from 1/8 to 1/16 (`mantissaSteps`, `widenedCode`). This describes scale spacing. It does not bound the full tensor reconstruction error. The logarithmically spaced relative weight table in upstream `paper/scripts/bsmf.py` is a separate code.

For an MF16-A adaptation, `31 × 48126 = 1,491,906` lies strictly between 2²⁰ and 2²¹. Its maximum shifted value is below 2³⁶ (`epilogueTop`). The 21-bit quotient-input guard is still beyond saturation. An implementation would also need to change the scale extraction, normalization, exponent search and saturation constants in `mf16a_need`. The proof covers the quotient and range calculations, leaving the full rounded epilogue outside its scope.

## 2. Four candidate lattices

The even divisors of 16 yield four layouts. Equation (2) gives `m₀ = 8 + R` and `K(m) = m + max(0, m − m₀)`. Evaluating it at 15 gives **max(15, 22 − R)**. When H = 2 both ranges have unit steps. The knee lies beyond the final index, so subtracting a final step of two would incorrectly predict 14.

| H | R | Knee | Kmax | max ∣z∣ | int32 self-dot Nmax | Worst error | Uniform MSE |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 1 | 9 | 21 | 21 | 4,869,577 | 1/21 | 19/37044 |
| 8 | 2 | 10 | 20 | 10 | 5,368,709 | 1/20 | 1/1920 |
| 4 | 4 | 12 | 18 | 11 | 6,628,035 | 1/18 | 1/1944 |
| 2 | 8 | 16 | 15 | 15 | 9,544,371 | 1/30 | 1/2700 |

The multiplier convention follows §4.2 where possible. Extract one factor of two at or above the knee when the node is even. For R = 1 the tail is **odd**, starting at 11 and ending at 21. A rule that always halves the tail loses information. The table uses the exact fallback shift zero. The int32 column is the floor of (2³¹ − 1)/Kmax². See `splits`, `kneeIdentity`, `endpointFormula`, `oddTail`, `factorExact`, `profile1` through `profile8` and `integerHorizon`.

The proposed `winner` uses h = 2, interpolating the unscaled units of MF4 and MF6. The normalized errors are independent of this choice. The 32 codes give 31 distinct signed integers with two zero encodings. Each weighted integer has magnitude at most 3,840 at T = 256. The existing row scale and block weight can therefore be applied to this grid. If a genuine step-two tail is required, R = 1 wins both error criteria among the remaining three, while R = 2 has the smallest multiplier.

For a normalized gap of width g the error peaks at its midpoint at g/2. Integrating the two symmetric halves gives $2\int_0^{g/2} t^2\ dt = g^3/12$. Thus one takes half the largest normalized gap for the radius and sums the cubic contributions for MSE. The Lean calculations use all 15 adjacent gaps. The real half-cell identities are in `MfAudit.Moments` (`leftOfMidpoint`, `rightOfMidpoint`, `midpoint` and `uniformIntegral`). The exact rational comparisons are `risks1` through `risks8`, `radiusOrder` and `mseOrder`. The optimum is specific to these criteria and the fixed unit-peak normalization.

## 3. What the CUDA casts actually allow

Upstream `bsmf/cuda/bsmf_kernels.cuh` adds a bias to a byte containing an unpacked magnitude. For any knee t ≤ 16 and m ≤ 15, `q = m + 128 − t` stays below 256, sets bit 7 exactly when m ≥ t, and then has low seven bits m − t. Masking and adding gives the exact lattice integer, safely inside a signed byte (`swar`, `byteSafe`). The proof starts with unpacked lanes. Five-bit extraction from a packed stream still needs its own layout.

The two dp4a results are cast to signed 16-bit separately. The multiplier and its double are cast to **unsigned** 16-bit. For T ≤ 256, the limiting μ values at T = 256 are as follows (`fusedLimits`, `fused31`).

| Multiplier | Int16 maximum μ | UInt16 maximum μ | Value at μ = 31 |
|---|---:|---:|---:|
| Tμ | 127 | 255 | 7,936 |
| 2Tμ | 63 | 127 | 15,872 |

For the documented low-plane envelope 127, **127BKmax ≤ 32767 iff BKmax ≤ 258**. The second plane has bound 91 and cannot be the tighter one. Upstream `bsmf/cuda/bsmf.cuh` (`split_k`) sends magnitudes above 127 to the second plane. MF8-U has only even nodes above 72, so the largest attainable low-plane value is 126. The exact boundary for these inputs is **BKmax ≤ 260**. Both bounds give the same cutoffs at the three requested block sizes (`xmad`, `planePeak`, `actualXmad`, `blockCuts`, `feasible`).

| B | Largest Kmax under 127 envelope | Feasible MF5 R | MF4-U bound | (1,1,2,2) bound |
|---:|---:|---|---:|---:|
| 8 | 32 | 1, 2, 4, 8 | 8,128 | 10,160 |
| 16 | 16 | 8 | 16,256 | 20,320 |
| 32 | 8 | none | 32,512 | 40,640 |

The conventional MF4-U margin at B = 32 is 255. The attainable margin is 511. The competing grid genuinely overflows the signed cast there. Repeat weight 10 and activation `decodeU 72 99 = 126` 32 times to obtain 40,320 (`xmadU`, `xmadQ`, `attainable`). An implementation can widen that intermediate or use a shorter block.

## 4. Two low-precision tiles suffice

Both single-E4M3 counts in §6 check out:

| Lattice | Single exact E4M3FN magnitudes | Remaining magnitudes |
|---|---:|---:|
| MF4-U | 8 / 8 | 0 |
| MF6-U | 27 / 32 | 5 |
| MF8-U | 44 / 128 | 84 |

Counts include zero and omit duplicate signs. The byte-domain `strip` function removes up to eight powers of two. For a nonzero byte, the odd part must be at most 3 for scaled E2M1 or 15 for scaled E4M3. Zero is separately representable. At shared external scale 2, the E2M1 magnitudes are 0, 1, 2, 3, 4, 6, 8 and 12. The only missing MF4 value is 5, represented by 4 + 1 (`mf4Exception`, `mf4Pair`).

For E4M3FN the audit uses actual positive codes 0 through 126 and counts in units of 2⁻⁹. Normal fields e and f decode to (8 + f)·2^(e−1) such units, and a subnormal decodes to f units. The last finite code gives 448. The inverse check covers every finite nonnegative code whose value is an integer. On 0 through 255 the odd-part test agrees with exact encode/decode equality (`top`, `inverse`, `byteCriterion`, `mf4Singles`, `mf6Singles`, `mf8Singles`).

For any byte n, split it as **16⌊n/16⌋ + (n mod 16)**. Both terms are exactly representable and nonnegative (`byteSplit`). Attach the original sign to both terms.

## 5. The FP32 budget survives four passes

Exact cutoffs for the sufficient condition N·Kₐ·Kᵦ ≤ 2²⁴ (`dot44`, `dot48`, `dot58`, `dot68`, `dot88`):

| Operands | Maximum product magnitude | Largest N |
|---|---:|---:|
| MF4 × MF4 | 64 | 262,144 |
| MF4 × MF8 | 1,456 | 11,522 |
| MF5 (R = 8) × MF8 | 2,730 | 6,145 |
| MF6 × MF8 | 7,644 | 2,194 |
| MF8 × MF8 | 33,124 | 506 |

For MF8, 506 products reach 16,760,744 and 507 reach 16,793,868 (so `506` is the sharp cutoff for the consecutive-integer sufficient condition `≤ 2²⁴`; because `MF8-U` nodes above `72` are even, ideal binary32 addition actually remains exact on even totals `< 2²⁵` at `N = 507` and first loses unit precision at `N = 508`). For nonnegative parts the four absolute products sum to (a₀ + a₁)(b₀ + b₁). The finite-set theorems `fourPassBlock` and `fourPass506` bound the total over arbitrary pairs satisfying the two magnitude limits (`submass`, `orderSafe`, `partialBudget`), so any order that uses each contribution at most once stays within the budget. By contrast, a subtractive split such as 15 = 16 − 1 on each side raises absolute product mass from 225 to 289 (`cancellationCost`).

## 6. When the alternate MF4 table wins

Normalize each grid by its own largest node. Uniform density favors U slightly; concentration near zero favors the smaller first step of Q (`1/10` vs. `1/8`).

| Step table | Nodes before normalization | Uniform MSE | MSE under 4(1 − x)³ |
|---|---|---:|---:|
| U = (1,1,1,2) | 0,1,2,3,4,5,6,8 | 7/3072 | 20503/15728640 |
| Q = (1,1,2,2) | 0,1,2,3,4,6,8,10 | 7/3000 | 427/375000 |

For adjacent nodes l and r, put h = (r − l)/2, a = 1 − l and b = 1 − r. Measure distance t inward from either endpoint. The two half-cells contribute

```text
∫₀ʰ t² [4(a − t)³ + 4(b + t)³] dt
  = 4 [(a³ + b³)h³/3 + 3(b² − a²)h⁴/4 + 3(a + b)h⁵/5].
```

Lean proves the real integral identity in `pairedIntegral`, and evaluates the seven adjacent-gap contributions in rational arithmetic in `flatU`, `flatQ`, `peakedU` and `peakedQ`. For a rational weight `α ∈ ℚ` (forming a convex probability density on `[0,1]` when `0 ≤ α ≤ 1`), the mixture `p_α(x) = (1 − α) + 4α(1 − x)³` favors **Q if and only if `α > 128000/513911 ≈ 0.24907`** (`crossover`, `tie`). Milder densities `2(1 − x)` and `3(1 − x)²` both still favor U.

## 7. Verification summary

Lean 4 (`v4.33.1`) verifies **60 proofs in [`MfAudit/DiscoveryMF5.lean`](MfAudit/DiscoveryMF5.lean) and 54 in [`MfAudit/TensorCoreFP8.lean`](MfAudit/TensorCoreFP8.lean)** (`114` total), relying solely on Lean's three standard axioms with zero `sorry` and no compiler-trust decision procedures.
