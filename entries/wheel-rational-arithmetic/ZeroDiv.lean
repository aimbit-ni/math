-- SPDX-License-Identifier: MIT
import ZeroDiv.Basic
import ZeroDiv.Laws
import ZeroDiv.Examples
import ZeroDiv.Epsilon

/-!
# ZeroDiv — Total Rational Arithmetic with Division by Zero (`WheelQ`)

Umbrella module importing all four components of the formalization:
* `ZeroDiv.Basic`    — `WheelQ = ℚ ∪ {∞, ⊥}`, total operation tables, and `ofRat : ℚ → WheelQ` (`ofRat_injective`).
* `ZeroDiv.Laws`     — unconditional identities, `↔` applicability criteria, sufficient fraction-addition regimes, counterexamples across 9 laws, and Carlström's wheel identities.
* `ZeroDiv.Examples` — table evaluation (`wheel_eval`), symbolic rewriting, and divergence under invalid rewrites.
* `ZeroDiv.Epsilon`  — real-variable limit theorems for denominator shift `a / (b + ε)` and Tikhonov `(a * b) / (b² + ε²)` regularization.
-/
