-- SPDX-License-Identifier: MIT
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import ZeroDiv.Basic

/-!
# `ε`-Regularization and Real-Analytic Limit Behavior

Numerical code sometimes replaces `a / b` by an `ε`-regularized surrogate near `b = 0`.
This module defines two standard surrogates, clarifies what question they actually compute,
and proves exact limit and divergence theorems over `ℝ` as `ε → 0`:

1. **Additive denominator shift** `divShift ε a b := a / (b + ε)`:
   * Evaluates `a / b'` at a shifted denominator `b' = b + ε`; at `b = 0` it returns `a / ε`
     (which for `a ≠ 0` depends on both the magnitude and sign of `ε`).
   * Merely relocates the zero-denominator pole from `b = 0` to `b = -ε` (`divShift_denom_eq_zero_iff`).
2. **Tikhonov damping** `divTikhonov ε a b := (a * b) / (b^2 + ε^2)`:
   * Has strictly positive denominator everywhere on `ℝ` whenever `ε ≠ 0` (`divTikhonov_denom_pos`),
     and converges to `a / b` for `b ≠ 0`, but forces the value `0` at `b = 0` (`divTikhonov_at_zero`).
-/

namespace ZeroDiv
namespace Epsilon

/-! ## 1. Surrogate Definitions and Fixed-`ε` Properties -/

/-- Shifted-denominator division `a / (b + ε)` (returns `0` when `b + ε = 0` by Mathlib's `x / 0 = 0` convention). -/
noncomputable def divShift (ε a b : ℝ) : ℝ := a / (b + ε)

/-- Rational analogue `a / (b + ε)` over `ℚ` (returns `0` when `b + ε = 0` by Mathlib's `x / 0 = 0` convention). -/
def divShiftQ (ε a b : ℚ) : ℚ := a / (b + ε)

/-- Tikhonov-regularized division `(a * b) / (b^2 + ε^2)` (returns `0` at `(b, ε) = (0, 0)` by Mathlib's `0 / 0 = 0` convention). -/
noncomputable def divTikhonov (ε a b : ℝ) : ℝ := (a * b) / (b ^ 2 + ε ^ 2)

/-- At `b = 0`, `divShift` evaluates to `a / ε` (`0` at `ε = 0` by Mathlib's `x / 0 = 0` convention, and dependent on `ε` whenever `a ≠ 0`). -/
theorem divShift_at_zero (ε a : ℝ) : divShift ε a 0 = a / ε := by
  simp [divShift]

/-- Shifting by `ε` relocates the zero denominator to `b = -ε`. -/
theorem divShift_denom_eq_zero_iff (ε b : ℝ) : b + ε = 0 ↔ b = -ε := by
  constructor <;> intro h <;> linarith

/-- For `ε ≠ 0`, Tikhonov's denominator `b^2 + ε^2` is strictly positive for all `b : ℝ`. -/
theorem divTikhonov_denom_pos {ε : ℝ} (hε : ε ≠ 0) (b : ℝ) : 0 < b ^ 2 + ε ^ 2 := by
  have h1 : 0 ≤ b ^ 2 := sq_nonneg b
  have h2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  linarith

/-- At `b = 0`, Tikhonov regularization suppresses the pole to `0` regardless of `a` and `ε`. -/
theorem divTikhonov_at_zero (ε a : ℝ) : divTikhonov ε a 0 = 0 := by
  simp [divTikhonov]

/-! ## 2. Limit Theorems and Directional Divergence -/

/-- **Theorem 1a (away from the pole, `b ≠ 0`, two-sided limit `ε → 0`):**
    `a / (b + ε) → a / b`. -/
theorem tendsto_divShift_of_ne_zero (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Filter.Tendsto (fun ε : ℝ => divShift ε a b) (nhds 0) (nhds (a / b)) := by
  unfold divShift
  have hden : Filter.Tendsto (fun ε : ℝ => b + ε) (nhds 0) (nhds b) := by
    simpa using (tendsto_const_nhds (x := b)).add (Filter.tendsto_id (x := nhds (0 : ℝ)))
  exact tendsto_const_nhds.div hden hb

/-- **Theorem 1b (away from the pole, `b ≠ 0`, Tikhonov limit `ε → 0`):**
    `(a * b) / (b^2 + ε^2) → a / b`. -/
theorem tendsto_divTikhonov_of_ne_zero (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Filter.Tendsto (fun ε : ℝ => divTikhonov ε a b) (nhds 0) (nhds (a / b)) := by
  unfold divTikhonov
  have hden : Filter.Tendsto (fun ε : ℝ => b ^ 2 + ε ^ 2) (nhds 0) (nhds (b ^ 2)) := by
    have hsq : Filter.Tendsto (fun ε : ℝ => ε ^ 2) (nhds 0) (nhds 0) := by
      simpa using (Filter.tendsto_id (x := nhds (0 : ℝ))).pow 2
    simpa using (tendsto_const_nhds (x := b ^ 2)).add hsq
  have hlim := (tendsto_const_nhds (x := a * b)).div hden (pow_ne_zero 2 hb)
  have heq : (a * b) / b ^ 2 = a / b := by
    field_simp [hb]
  rwa [heq] at hlim

/-- **Theorem 2a (at the pole `b = 0`, `a > 0`, right-hand limit `ε → 0⁺`):**
    `divShift ε a 0 = a / ε → +∞` (`Filter.atTop`). -/
theorem tendsto_divShift_zero_right_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun ε : ℝ => divShift ε a 0) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hinv := (Filter.tendsto_atTop.mp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))) (B / a)
  filter_upwards [hinv] with ε hε
  simp only [divShift, zero_add, div_eq_mul_inv]
  have hmul : a * (B / a) ≤ a * ε⁻¹ := mul_le_mul_of_nonneg_left hε (le_of_lt ha)
  rwa [mul_div_cancel₀ B (ne_of_gt ha)] at hmul

/-- **Theorem 2b (at the pole `b = 0`, `a > 0`, left-hand limit `ε → 0⁻`):**
    `divShift ε a 0 = a / ε → -∞` (`Filter.atBot`); opposite one-sided limits motivate
    an unsigned projective infinity `WheelQ.inf` when no approach sign is fixed. -/
theorem tendsto_divShift_zero_left_atBot {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun ε : ℝ => divShift ε a 0) (nhdsWithin 0 (Set.Iio 0)) Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro B
  have hneg :
      Filter.Tendsto (fun ε : ℝ => -ε) (nhdsWithin 0 (Set.Iio 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using continuous_neg.tendsto (0 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : ε < 0)
      exact neg_pos.mpr hε
  have hinv :=
    (Filter.tendsto_atTop.mp ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp hneg)) ((-B) / a)
  filter_upwards [hinv] with ε hε
  simp only [Function.comp_apply, divShift, zero_add, div_eq_mul_inv] at hε ⊢
  have hmul : a * ((-B) / a) ≤ a * (-ε)⁻¹ := mul_le_mul_of_nonneg_left hε (le_of_lt ha)
  rw [mul_div_cancel₀ (-B) (ne_of_gt ha), inv_neg, mul_neg] at hmul
  linarith

/-- **Theorem 2c (no finite two-sided limit at `b = 0` for `a ≠ 0`):**
    there is no `L : ℝ` to which `divShift ε a 0` converges on the punctured neighborhood `nhdsWithin 0 {0}ᶜ`. -/
theorem not_exists_finite_limit_divShift_zero {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun ε : ℝ => divShift ε a 0) (nhdsWithin 0 {0}ᶜ) (nhds L) := by
  rintro ⟨L, hL⟩
  let u : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n => inv_pos.mpr (by positivity)
  have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n => ne_of_gt (hu_pos n)
  have hu_nhds : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hnat
  have hu_within : Filter.Tendsto u Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_nhds
      (Filter.Eventually.of_forall hu_ne)
  have h_prod_zero :
      Filter.Tendsto (fun n : ℕ => divShift (u n) a 0 * u n) Filter.atTop (nhds 0) := by
    simpa using (hL.comp hu_within).mul hu_nhds
  have h_prod_const :
      Filter.Tendsto (fun n : ℕ => divShift (u n) a 0 * u n) Filter.atTop (nhds a) := by
    have heq : (fun n : ℕ => divShift (u n) a 0 * u n) = fun _ => a := by
      funext n
      simp [divShift, div_mul_cancel₀ a (hu_ne n)]
    rw [heq]
    exact tendsto_const_nhds
  exact ha (tendsto_nhds_unique h_prod_const h_prod_zero)

/-- **Theorem 3 (path-dependent limits at `(0, 0)`):**
    for every prescribed real value `c : ℝ`, approaching `(0, 0)` along the punctured ray `nhdsWithin 0 {0}ᶜ`
    with `(a(ε), b(ε)) = (c * ε, ε)` yields `(c * ε) / ε → c` (at `ε = 0` itself `(c * 0) / 0 = 0` by Mathlib's convention), motivating `0 / 0 = bot`. -/
theorem tendsto_zero_over_zero_any_value (c : ℝ) :
    Filter.Tendsto (fun ε : ℝ => c * ε) (nhds 0) (nhds 0) ∧
    Filter.Tendsto (fun ε : ℝ => ε) (nhds 0) (nhds 0) ∧
    Filter.Tendsto (fun ε : ℝ => (c * ε) / ε) (nhdsWithin 0 {0}ᶜ) (nhds c) := by
  refine ⟨?_, Filter.tendsto_id, ?_⟩
  · simpa using (tendsto_const_nhds (x := c)).mul (Filter.tendsto_id (x := nhds (0 : ℝ)))
  · refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    exact (mul_div_cancel_right₀ c hε).symm

end Epsilon
end ZeroDiv
