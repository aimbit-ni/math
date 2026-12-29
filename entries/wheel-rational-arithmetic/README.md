# Total Rational Wheel Arithmetic (`WheelQ`) and `ε`-Regularization in Lean 4 (`ZeroDiv`)

Formal specification, algebraic applicability-domain characterization, and real-variable limit comparison for a total rational arithmetic system with globally defined division (including by `0`), formalized in **Lean 4 (`v4.33.1`) / Mathlib** (**173 verified proofs**, `0 sorry`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, no `native_decide` or `bv_decide`).

---

## 1. The Rational Wheel $\mathrm{WheelQ} = \mathbb{Q} \cup \lbrace \infty, \bot \rbrace$

[`ZeroDiv/Basic.lean`](ZeroDiv/Basic.lean) constructs Carlström's algebraic **wheel of rationals** (Jesper Carlström, *"Wheels – on division by zero"*, *Mathematical Structures in Computer Science* **14**(1), 143–184, 2004, [DOI `10.1017/S0960129503004110`](https://doi.org/10.1017/S0960129503004110)) in canonical inductive normal form:
- `WheelQ.fin (q : ℚ)` — exact finite rational (`ofRat : ℚ → WheelQ`, injective by `ofRat_injective`),
- `WheelQ.inf` (`∞`) — unsigned projective infinity (`a / 0` for finite `a ≠ 0`),
- `WheelQ.bot` (`⊥`) — absorbing indeterminate element (`0 / 0`, `∞ + ∞`, `∞ - ∞`, `0 * ∞`, `∞ / ∞`).

**Why a single projective `∞` (`+∞ = -∞`)?**
Exact rational zero `0 : ℚ` has no sign (`+0 = -0`). Identifying `+∞` and `-∞` as the point at infinity of the rational projective line $\mathbb{Q}\mathbf{P}^1$ yields three unconditional structural properties simultaneously:
1. Multiplicative inversion `x⁻¹` is total and a **global involution**: `(x⁻¹)⁻¹ = x` for all `x : WheelQ` (`0 ↔ ∞`, `⊥ ↔ ⊥`).
2. Product inversion holds unconditionally everywhere: `(x * y)⁻¹ = x⁻¹ * y⁻¹` (and hence `(a / b) / (c / d) = (a * d) / (b * c)` everywhere).
3. Both `(WheelQ, +, 0)` and `(WheelQ, *, 1)` form **commutative monoids** (`AddCommMonoid WheelQ`, `CommMonoid WheelQ`).

### Complete Operation Tables (`a, b ∈ ℚ`, with nonzero conditions indicated where needed)

| `x + y` (`a, b ∈ ℚ`) | `fin b` | `inf` (`∞`) | `bot` (`⊥`) |
|---|---|---|---|
| **`fin a`** | `fin (a + b)` | `inf` | `bot` |
| **`inf` (`∞`)** | `inf` | `bot` | `bot` |
| **`bot` (`⊥`)** | `bot` | `bot` | `bot` |

| `x * y` | `fin 0` | `fin b` (`b ≠ 0`) | `inf` (`∞`) | `bot` (`⊥`) |
|---|---|---|---|---|
| **`fin 0`** | `fin 0` | `fin 0` | `bot` | `bot` |
| **`fin a` (`a ≠ 0`)** | `fin 0` | `fin (a * b)` | `inf` | `bot` |
| **`inf` (`∞`)** | `bot` | `inf` | `inf` | `bot` |
| **`bot` (`⊥`)** | `bot` | `bot` | `bot` | `bot` |

Subtraction is `x - y := x + (-y)` (`-fin a = fin (-a)`, `-inf = inf`, `-bot = bot`) and division is `x / y := x * y⁻¹` (`0⁻¹ = inf`, `inf⁻¹ = 0`, `bot⁻¹ = bot`). Unlike Mathlib's `a / 0 = 0` convention on `ℚ`, `ofRat_div_zero_ne` proves `ofRat (a / 0) ≠ ofRat a / ofRat 0` for **every** `a : ℚ`.

---

## 2. Applicability Criteria, Sufficient Regimes & Counterexamples Across 9 Classical Laws

Write `IsFinite x` for `x = fin q` (`x ∉ {∞, ⊥}`) and `IsFiniteNonzero x` for `x = fin q` with `q ≠ 0` (`x ∉ {0, ∞, ⊥}`):

| # | Classical Law | Unconditional | Formal Characterization in [`ZeroDiv/Laws.lean`](ZeroDiv/Laws.lean) | Key Theorems | Certified Counterexample |
|---:|---|---|---|---|---|
| 1 | `(a / b) * b = a` | **False** | Exact pointwise: `IsFiniteNonzero b ∨ a = ⊥` (`↔`); universal in `a`: `IsFiniteNonzero b` (`↔`) | `div_mul_cancel_iff`, `forall_div_mul_cancel_iff` | `(1/0)*0 = ⊥ ≠ 1`; `(0/0)*0 = ⊥ ≠ 0` |
| 2 | `(a * c) / (b * c) = a / b` | **False** | Exact pointwise: `IsFiniteNonzero c ∨ a / b = ⊥` (`↔`); universal in `a, b`: `IsFiniteNonzero c` (`↔`) | `mul_div_mul_right_iff`, `forall_mul_div_mul_right_iff` | `(1*0)/(2*0) = ⊥ ≠ 1/2`; `c = ∞` |
| 3 | `a * c = b * c ⇒ a = b` | **False** | Exact universal in `a, b`: `IsFiniteNonzero c` (`↔`) | `mul_right_cancel_of_isFiniteNonzero`, `forall_mul_right_cancel_iff` | `1 * c = 2 * c` for `c ∈ {0, ∞, ⊥}` |
| 4 | `a / a = 1` | **False** | Exact pointwise: `IsFiniteNonzero a` (`↔`); otherwise `a / a = ⊥` | `div_self_eq_one_iff`, `div_self_eq_bot_of_not_isFiniteNonzero` | `a ∈ {0, ∞, ⊥}` gives `⊥ ≠ 1` |
| 5 | `a/b + c/d = (ad + bc)/(bd)` | **False** | Two sufficient (`→`) regimes: **A)** all `a, b, c, d` finite (**even when `b = 0` or `d = 0`!**); **B)** `IsFiniteNonzero b ∧ IsFiniteNonzero d` for any `a, c` | `div_add_div_of_isFinite`, `div_add_div_of_denom_isFiniteNonzero` | `1/∞ + 1/1 = 1 ≠ ⊥`; `1/0 + 1/∞ = ∞ ≠ ⊥` |
| 6 | `(ab)⁻¹ = a⁻¹ b⁻¹`, `(a⁻¹)⁻¹ = a` | **True everywhere** | Unconditional identities across all `WheelQ` (also `(a/b)/(c/d) = (ad)/(bc)` everywhere) | `mul_inv`, `inv_inv`, `div_div_eq_mul_div` | None (identities) |
| 7 | `(a + b) * c = a * c + b * c` | **False** | Exact universal in `a, b`: `c ≠ ∞` (`↔`). Carlström's `+ 0 * c` identities `(a+b)c + 0c = ac + bc` and `(x + yz)/y = x/y + z + 0y` hold **everywhere** | `forall_add_mul_iff`, `wheel_add_mul`, `wheel_add_mul_div` | `(1+1)*∞ = ∞ ≠ ⊥ = ∞ + ∞` |
| 8 | Associativity of `+` and `*` | **True everywhere** | Unconditional identities across all `WheelQ` (`AddCommMonoid`, `CommMonoid`) | `add_assoc`, `mul_assoc` | None (identities) |
| 9 | `0 * a = 0` | **False** | Exact pointwise: `0 * a = 0 ↔ IsFinite a` and `0 * a = ⊥ ↔ IsSpecial a` | `zero_mul_eq_zero_iff`, `zero_mul_eq_bot_iff` | `0 * ∞ = ⊥ ≠ 0`; `0 * ⊥ = ⊥ ≠ 0` |

[`ZeroDiv/Examples.lean`](ZeroDiv/Examples.lean) contrasts kernel-checked concrete calculation (`wheel_eval`) against symbolic rewrites (`rw [...]`) and proves four explicit divergence theorems (`divergence_example_1`..`4`, including `divergence_example_3_sophism_blocked` blocking `(5 * 0) / 0 = (9 * 0) / 0 ⇝ 5 = 9`).

---

## 3. Real-Variable Comparison with `ε`-Regularization (`ZeroDiv/Epsilon.lean`)

[`ZeroDiv/Epsilon.lean`](ZeroDiv/Epsilon.lean) formalizes two regularized real-division surrogates over `ℝ` and proves their exact `ε → 0` limiting behavior:
1. **Denominator shift `divShift ε a b = a / (b + ε)`:**
   - Relocates the zero-denominator pole to `b = -ε` (`divShift_denom_eq_zero_iff`) and converges to `a / b` when `b ≠ 0` (`tendsto_divShift_of_ne_zero`).
   - At `b = 0` with `a > 0`, diverges to `+∞` as `ε → 0⁺` (`tendsto_divShift_zero_right_atTop`), diverges to `-∞` as `ε → 0⁻` (`tendsto_divShift_zero_left_atBot`), and admits **no finite two-sided limit** on `0 < |ε|` for any `a ≠ 0` (`not_exists_finite_limit_divShift_zero`).
2. **Tikhonov damping `divTikhonov ε a b = (a * b) / (b^2 + ε^2)`:**
   - Has strictly positive denominator everywhere for `ε ≠ 0` (`divTikhonov_denom_pos`) and converges to `a / b` for `b ≠ 0` (`tendsto_divTikhonov_of_ne_zero`), while evaluating to `0` at `b = 0` (`divTikhonov_at_zero`).
3. **Ray path-dependence at `(0, 0)` (`tendsto_zero_over_zero_any_value`):**
   - For **every** real constant `c : ℝ`, approaching `(0, 0)` along `(c * ε, ε)` (`ε ≠ 0`) yields `(c * ε) / ε → c`, motivating the algebraic indeterminate `0 / 0 = ⊥`.

---

## Module Summary & Verification

| Module | Proofs | Contents |
|---|---:|---|
| [`ZeroDiv/Basic.lean`](ZeroDiv/Basic.lean) | **73** | `WheelQ`, total operations, `ofRat : ℚ → WheelQ` (`ofRat_injective`), `wheel_eval` tactic |
| [`ZeroDiv/Laws.lean`](ZeroDiv/Laws.lean) | **65** | `AddCommMonoid` / `CommMonoid`, 9 laws (`↔` criteria, sufficient regimes & counterexamples), Carlström wheel identities |
| [`ZeroDiv/Examples.lean`](ZeroDiv/Examples.lean) | **25** | Concrete table evaluation, symbolic rewrites, and 4 invalid-rewrite divergence proofs |
| [`ZeroDiv/Epsilon.lean`](ZeroDiv/Epsilon.lean) | **10** | Shift vs. Tikhonov `ε`-regularization and directional real-limit theorems |
| **Total** | **173** | `0 sorry`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only (`173/173` checked in [`Axioms.lean`](Axioms.lean)) |

From the repository root:

```bash
lake exe cache get
lake build ZeroDiv
lake env lean -DElab.async=false -E hasSorry entries/wheel-rational-arithmetic/Axioms.lean
```

## Open Directions

- **Exact `↔` characterization of common-denominator addition & polynomial evaluation:** Close the gap between the two sufficient regimes for Law 5 (`a/b + c/d = (ad + bc)/(bd)`) by characterizing all special-value exceptions `(a, b, c, d) ∈ WheelQ^4`, and lift `WheelQ` evaluation to univariate polynomials and rational functions.
- **Complex projective wheel & interval extensions:** Extend `WheelQ` to the complex projective Riemann-sphere wheel $\mathbb{C}\mathbf{P}^1 \cup \lbrace \bot \rbrace$ and compare wheel interval enclosures against projective rational interval arithmetic.

## Citation

```bibtex
@misc{ioannidis2026wheelrational,
  author       = {Ioannidis, Nikolaos},
  title        = {Total Rational Wheel Arithmetic ({WheelQ}) and $\varepsilon$-Regularization Limits in {Lean 4}},
  year         = {2026},
  howpublished = {\url{https://github.com/aimbit-ni/math/tree/main/entries/wheel-rational-arithmetic}}
}
```
