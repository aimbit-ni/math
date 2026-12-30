-- SPDX-License-Identifier: MIT
import MD4Preimage.Spec
import MD4Preimage.N39Borrow
import MD4Preimage.Round1Subspace
import MD4Preimage.PaddedRFC1320
import MD4Preimage.Witnesses

/-!
# Step-Reduced and RFC 1320 Padded MD4 Preimage Theorems (`MD4Preimage`)

Umbrella module importing all five components of the formalization:
* `MD4Preimage.Spec`           — 32-bit primitives, RFC 1320 MD4 compression and length padding, `7/7` Appendix A.5 test vectors, and step/schedule algebra.
* `MD4Preimage.N39Borrow`      — Theorem 1: 5-stage Kogge–Stone parallel-prefix borrow recurrence, exact feasibility filter, bijective `(u, v)` parameterization, and 39-step closure.
* `MD4Preimage.Round1Subspace` — Theorems 2 & 3: 40–44-step 11-pin Round-1 subspace consistency and 45-step zero-cross-term Step-28 meet-in-the-middle decoupling.
* `MD4Preimage.PaddedRFC1320`  — Theorems 4 & 5: single-block 55-byte (40-step) and two-block 119-byte (45-step) full RFC 1320 padded MD4 preimage theorems.
* `MD4Preimage.Witnesses`      — Concrete benchmark target `T^(0)` and kernel-verified preimage witnesses across all six headline settings with `N ± 1` negative controls.
-/
