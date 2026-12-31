-- SPDX-License-Identifier: MIT
import ZeroDiv.Laws

/-!
# Definitional Evaluation, Symbolic Rewriting, and Invalid-Rewrite Divergence

Separates two distinct equality mechanisms in `WheelQ`:
1. **Concrete evaluation via operation tables** (`rfl` and `wheel_eval`, which unfolds `WheelQ`
   operation tables via `simp` and normalizes rational numerals via `norm_num`).
2. **Symbolic rewriting** (`rw [...]` over universally quantified `a b c d : ℚ`).
Also formalizes four classic divergence / sophism examples arising when field laws are
applied outside their proved `WheelQ` domains.
-/

namespace ZeroDiv
namespace Examples

open WheelQ

/-! ## Part A. Concrete Evaluation via Operation Tables -/

/-- 1. Nonzero rationals divided by zero (positive and negative map to the same projective `∞`). -/
theorem calc_nonzero_div_zero_pos : (5 : WheelQ) / 0 = inf := by wheel_eval
theorem calc_nonzero_div_zero_neg : (-3 : WheelQ) / 0 = inf := by wheel_eval
theorem calc_pos_neg_poles_equal  : (5 : WheelQ) / 0 = (-3 : WheelQ) / 0 := by wheel_eval

/-- 2. Zero divided by zero reduces definitionally (`rfl`) to `bot`. -/
theorem calc_zero_div_zero : (0 : WheelQ) / 0 = bot := rfl

/-- 3. Subsequent addition and multiplication involving special values. -/
theorem calc_pole_add_finite  : ((5 : WheelQ) / 0) + 7 = inf := by wheel_eval
theorem calc_pole_mul_nonzero : ((5 : WheelQ) / 0) * (-2 : WheelQ) = inf := by wheel_eval
theorem calc_pole_mul_pole    : ((5 : WheelQ) / 0) * ((-3 : WheelQ) / 0) = inf := by wheel_eval
theorem calc_pole_add_pole    : ((5 : WheelQ) / 0) + ((-5 : WheelQ) / 0) = bot := by wheel_eval
theorem calc_pole_mul_zero    : ((5 : WheelQ) / 0) * 0 = bot := by wheel_eval
theorem calc_bot_absorbs_all  : (((0 : WheelQ) / 0) + 42) * 7 = bot := rfl

/-- 4. Double inversion and projection of `∞` back to `0`. -/
theorem calc_inv_of_pole     : ((5 : WheelQ) / 0)⁻¹ = 0 := by wheel_eval
theorem calc_one_div_pole    : (1 : WheelQ) / ((5 : WheelQ) / 0) = 0 := by wheel_eval
theorem calc_double_inv_zero : ((0 : WheelQ)⁻¹)⁻¹ = 0 := rfl
theorem calc_double_inv_inf  : ((inf : WheelQ)⁻¹)⁻¹ = inf := rfl
theorem calc_double_inv_bot  : ((bot : WheelQ)⁻¹)⁻¹ = bot := rfl

/-- 5a. Valid common-factor cancellation (`c = 3`). -/
theorem calc_valid_cancellation_concrete :
    ((6 : WheelQ) * 3) / (4 * 3) = (6 : WheelQ) / 4 := by wheel_eval

/-- 5b. Invalid common-factor cancellation at `c = 0` and `c = ∞`: LHS is `bot`, RHS is `fin (3/2)`. -/
theorem calc_invalid_cancellation_zero :
    ((6 : WheelQ) * 0) / (4 * 0) = bot ∧
    (6 : WheelQ) / 4 = fin (3 / 2) ∧
    ((6 : WheelQ) * 0) / (4 * 0) ≠ (6 : WheelQ) / 4 := by wheel_eval

theorem calc_invalid_cancellation_inf :
    ((6 : WheelQ) * inf) / (4 * inf) = bot ∧
    ((6 : WheelQ) * inf) / (4 * inf) ≠ (6 : WheelQ) / 4 := by wheel_eval

/-! ## Part B. Symbolic Rewriting over Universally Quantified Variables -/

/-- Rewriting `(a * c) / (b * c) = a / b` for symbolic `a, b, c : ℚ` with `c ≠ 0` (including `b = 0`). -/
theorem rewrite_symbolic_cancellation (a b c : ℚ) (hc : c ≠ 0) :
    (ofRat a * ofRat c) / (ofRat b * ofRat c) = ofRat a / ofRat b := by
  have hc_unit : (ofRat c).IsFiniteNonzero := hc
  rw [mul_div_mul_right_of_isFiniteNonzero (ofRat a) (ofRat b) hc_unit]

/-- Adding a pole `a / 0` to a finite fraction `c / d` via `div_add_div_of_isFinite` (`a ≠ 0, d ≠ 0`). -/
theorem rewrite_symbolic_pole_plus_rat (a c d : ℚ) (ha : a ≠ 0) (hd : d ≠ 0) :
    (ofRat a / 0) + (ofRat c / ofRat d) = inf := by
  have h1 : (ofRat a).IsFinite := trivial
  have h2 : (0 : WheelQ).IsFinite := trivial
  have h3 : (ofRat c).IsFinite := trivial
  have h4 : (ofRat d).IsFinite := trivial
  rw [div_add_div_of_isFinite h1 h2 h3 h4]
  simp only [zero_eq_fin, ofRat_eq_fin, fin_mul_fin, fin_add_fin]
  have hnum : a * d + 0 * c ≠ 0 := by
    rw [MulZeroClass.zero_mul, _root_.add_zero]
    exact mul_ne_zero ha hd
  have hden : (0 : ℚ) * d = 0 := MulZeroClass.zero_mul d
  rw [hden, div_zero_of_ne_zero hnum]

/-- Symbolic inversion of a pole `(a / 0)⁻¹ = 0` for arbitrary `a ≠ 0`. -/
theorem rewrite_inv_of_symbolic_pole (a : ℚ) (ha : a ≠ 0) :
    (ofRat a / 0)⁻¹ = 0 := by
  rw [div_eq_mul_inv, mul_inv, inv_inv]
  rw [ofRat_eq_fin, zero_eq_fin, inv_fin_of_ne_zero ha, fin_mul_fin]
  simp

/-! ## Part C. Divergence Under Unjustified Field Rewrites -/

/-- **Example 1 (illegal distributivity at `∞`):** `(1 + 1) * (1 / 0) = inf`,
    whereas `1 * (1 / 0) + 1 * (1 / 0) = bot`. -/
def expr1_honest : WheelQ := ((1 : WheelQ) + 1) * ((1 : WheelQ) / 0)
def expr1_illegal_distrib : WheelQ := (1 : WheelQ) * ((1 : WheelQ) / 0) + 1 * ((1 : WheelQ) / 0)

theorem divergence_example_1 :
    expr1_honest = inf ∧ expr1_illegal_distrib = bot ∧ expr1_honest ≠ expr1_illegal_distrib := by
  unfold expr1_honest expr1_illegal_distrib
  wheel_eval

/-- **Example 2 (illegal zero annihilation `0 * x ⇝ 0`):** `0 * (1 / 0) + 7 = bot ≠ 7`. -/
def expr2_honest : WheelQ := (0 : WheelQ) * ((1 : WheelQ) / 0) + 7
def expr2_illegal_zero_mul : WheelQ := (0 : WheelQ) + 7

theorem divergence_example_2 :
    expr2_honest = bot ∧ expr2_illegal_zero_mul = 7 ∧ expr2_honest ≠ expr2_illegal_zero_mul := by
  unfold expr2_honest expr2_illegal_zero_mul
  wheel_eval

/-- **Example 3 (blocking the classic `(5 * 0) / 0 = (9 * 0) / 0 ⇝ 5 = 9` sophism):**
    Both sides equal `bot`, while illegal cancellation `(a * 0) / 0 ⇝ a` is blocked. -/
def expr3_lhs : WheelQ := ((5 : WheelQ) * 0) / 0
def expr3_rhs : WheelQ := ((9 : WheelQ) * 0) / 0

theorem divergence_example_3_sophism_blocked :
    expr3_lhs = bot ∧
    expr3_rhs = bot ∧
    expr3_lhs = expr3_rhs ∧
    (5 : WheelQ) ≠ 9 := by
  unfold expr3_lhs expr3_rhs
  wheel_eval

/-- **Example 4 (illegal common denominator at `b = 1 / 0 = ∞`):**
    `1 / (1 / 0) + 1 / 1 = 1`, whereas `(1*1 + (1/0)*1) / ((1/0)*1) = bot`. -/
def expr4_honest : WheelQ := (1 : WheelQ) / ((1 : WheelQ) / 0) + 1 / 1
def expr4_illegal_common_denom : WheelQ :=
  ((1 : WheelQ) * 1 + ((1 : WheelQ) / 0) * 1) / (((1 : WheelQ) / 0) * 1)

theorem divergence_example_4 :
    expr4_honest = 1 ∧
    expr4_illegal_common_denom = bot ∧
    expr4_honest ≠ expr4_illegal_common_denom := by
  unfold expr4_honest expr4_illegal_common_denom
  wheel_eval

end Examples
end ZeroDiv
