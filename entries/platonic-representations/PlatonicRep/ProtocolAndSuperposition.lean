-- SPDX-License-Identifier: MIT
import PlatonicRep.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Spectral Translation Gain, Residual Repair Pitfalls, and Superposition Nullspaces

The module treats three questions about linear maps between representations.

* `modeGain` is the gain of one canonical mode under a filtered whitened Procrustes map. Its two
  parameters lead from whitened Procrustes to the ridge weighting and to soft thresholding.
* `repairedDelta` is the output of a residual block repaired by a factorized map. The theorems
  explain why the error of the full residual state can hide a wrong jump, and why two factors
  that both start at zero receive no first-order signal.
* A dictionary with more features than dimensions has a nonzero feature combination that every
  linear stitching map sends to zero.
-/

open Matrix

namespace PlatonicRep.ProtocolAndSuperposition

/-! ### Mode gain of a filtered whitened Procrustes map -/

/-- Gain of a canonical mode with correlation `ρ` under floor `τ` and power `p`.

The theorems assume `0 < ρ`. At `ρ = 0` the quotient `τ / ρ` is `0` by Mathlib's convention. -/
noncomputable def modeGain (τ : ℝ) (p : ℕ) (ρ : ℝ) : ℝ := max (1 - τ / ρ) 0 * ρ ^ p

private lemma one_sub_div_nonpos {τ ρ : ℝ} (hρ : 0 < ρ) (h : ρ ≤ τ) : 1 - τ / ρ ≤ 0 := by
  have sign0' : 0 < τ := by linarith only [h, show (0 : ℝ) < ρ by positivity]
  have key0 : (1 : ℝ) ≤ τ * ρ⁻¹ := le_of_eq_of_le (by field_simp) (le_of_le_of_eq (mul_le_mul_of_nonneg_left h (show 0 ≤ ρ⁻¹ by positivity)) (by ring1))
  have goal' : (1 : ℝ) + (-1 : ℝ) * τ * ρ⁻¹ ≤ (0 : ℝ) := by linarith only [key0, show (0 : ℝ) < τ * ρ⁻¹ by positivity]
  exact le_of_eq_of_le (by ring1) (le_of_le_of_eq goal' (by ring1))

private lemma max_zero_mul_of_nonpos {x : ℝ} (y : ℝ) (h : x ≤ 0) : max x 0 * y = 0 := by grind

/-- Modes at or below the floor are removed, whatever the power. -/
theorem modeGain_hard_threshold_zero {τ ρ : ℝ} (p : ℕ) (hρ : 0 < ρ) (h : ρ ≤ τ) :
    modeGain τ p ρ = 0 := by exact max_zero_mul_of_nonpos _ (one_sub_div_nonpos hρ h)

private lemma gain_mul {τ ρ : ℝ} (hρ : 0 < ρ) : (1 - τ / ρ) * ρ = ρ - τ := by field_simp

private lemma max_gain_mul {ρ : ℝ} (x : ℝ) (hρ : 0 < ρ) : max x 0 * ρ = max (x * ρ) 0 := by cases max_cases (x * ρ) 0 <;> cases max_cases x 0 <;> nlinarith

private lemma modeGain_power_one (τ ρ : ℝ) : modeGain τ 1 ρ = max (1 - τ / ρ) 0 * ρ := by
  (
    unfold modeGain
    ring
  )

/-- Power `1` with floor `τ` is soft thresholding of the canonical correlation. -/
theorem modeGain_soft_threshold {τ ρ : ℝ} (hρ : 0 < ρ) : modeGain τ 1 ρ = max (ρ - τ) 0 := by simp_all [modeGain_power_one, max_gain_mul, gain_mul]

private lemma modeGain_unit (ρ : ℝ) : modeGain 0 0 ρ = 1 := by simp [modeGain]

private lemma modeGain_linear (ρ : ℝ) : modeGain 0 1 ρ = ρ := by simp [modeGain]

private lemma max_sub_of_lt {τ ρ : ℝ} (h : τ < ρ) : max (ρ - τ) 0 = ρ - τ := by grind

private lemma modeGain_soft_of_lt {τ ρ : ℝ} (hρ : 0 < ρ) (h : τ < ρ) : modeGain τ 1 ρ = ρ - τ := by
  rw [modeGain_soft_threshold]
  · exact max_sub_of_lt ‹_›
  · linarith [max_sub_of_lt h]

/-- Without a floor, power `0` gives every mode unit gain (whitened Procrustes) and power `1` gives
it the gain `ρ` (the ridge weighting). A floor `τ < ρ` lowers the latter to `ρ - τ`. -/
theorem modeGain_whitened_vs_ridge_duality {ρ : ℝ} (hρ : 0 < ρ) :
    modeGain 0 0 ρ = 1 ∧ modeGain 0 1 ρ = ρ ∧ ∀ τ < ρ, modeGain τ 1 ρ = ρ - τ := by exact ⟨modeGain_unit ρ, modeGain_linear ρ, fun τ => modeGain_soft_of_lt hρ⟩

/-! ### Scoring and training a repaired residual block -/

private lemma entry_mul_self_nonneg {d : ℕ} (v : Fin d → ℝ) (i : Fin d) (_hi : i ∈ Finset.univ) :
    0 ≤ v i * v i := by
      have goal' : (0 : ℝ) ≤ v i ^ 2 := by linarith only [show (0 : ℝ) ≤ v i ^ 2 by positivity]
      exact le_of_eq_of_le (by ring1) (le_of_le_of_eq goal' (by ring1))

private lemma dot_self_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v := by
  apply Finset.sum_nonneg
  apply entry_mul_self_nonneg

private lemma l2norm_sq {d : ℕ} (v : Fin d → ℝ) : l2norm v ^ 2 = v ⬝ᵥ v := by exact Real.sq_sqrt (dot_self_nonneg v)

/-- The skip stream cancels from the error of the full state, but not from its reference norm. -/
theorem skip_stream_error_eq {d : ℕ} (u Δ Δhat : Fin d → ℝ) :
    l2norm ((u + Δhat) - (u + Δ)) = l2norm (Δhat - Δ) := by norm_num

private lemma inverted_jump_sq {d : ℕ} (Δ : Fin d → ℝ) : l2norm (-Δ - Δ) ^ 2 = 4 * l2norm Δ ^ 2 := by
  rw [l2norm_sq (-Δ - Δ)]
  try rw [l2norm_sq Δ]
  simp
  ring1

private lemma four_ratio {x : ℝ} (hx : 0 < x) : 1 - 4 * x ^ 2 / x ^ 2 = -3 := by field_simp; ring

/-- An inverted jump `-Δ` has squared error `4 ‖Δ‖²`, that is `R² = -3` against the zero baseline. -/
theorem inverted_jump_r2 {d : ℕ} {Δ : Fin d → ℝ} (hΔ : 0 < l2norm Δ) :
    1 - l2norm (-Δ - Δ) ^ 2 / l2norm Δ ^ 2 = -3 := by
      rw [inverted_jump_sq]
      exact four_ratio ‹_›

private lemma dot_add_self {d : ℕ} (u v : Fin d → ℝ) :
    (u + v) ⬝ᵥ (u + v) = u ⬝ᵥ u + 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
      simp only [dotProduct_add, add_dotProduct]
      simp only [dotProduct_comm] at *
      ring1

private lemma l2norm_add_sq {d : ℕ} (u v : Fin d → ℝ) :
    l2norm (u + v) ^ 2 = l2norm u ^ 2 + 2 * (u ⬝ᵥ v) + l2norm v ^ 2 := by simp only [l2norm_sq, dot_add_self]

private lemma l2norm_add_sq_of_orthogonal {d : ℕ} {u Δ : Fin d → ℝ} (h : u ⬝ᵥ Δ = 0) :
    l2norm (u + Δ) ^ 2 = l2norm u ^ 2 + l2norm Δ ^ 2 := by
      rw [l2norm_add_sq]
      linarith [l2norm_add_sq Δ Δ]

private lemma four_le_of_dominant {ε a b : ℝ} (hε : 0 < ε) (h : (4 / ε - 1) * b ≤ a) :
    4 * b ≤ ε * (a + b) := by
      have key0 : (4 : ℝ) * b + (-1 : ℝ) * b * ε ≤ ε * a := le_of_eq_of_le (by (field_simp; ring1)) (le_of_le_of_eq (mul_le_mul_of_nonneg_left h (show 0 ≤ ε by positivity)) (by ring1))
      have goal' : (4 : ℝ) * b ≤ ε * a + b * ε := by linarith only [key0]
      exact le_of_eq_of_le (by ring1) (le_of_le_of_eq goal' (by ring1))

private lemma skip_inverted_sq {d : ℕ} (u Δ : Fin d → ℝ) :
    l2norm ((u + -Δ) - (u + Δ)) ^ 2 = 4 * l2norm Δ ^ 2 := by
      rw [skip_stream_error_eq]
      apply inverted_jump_sq

/-- A dominant orthogonal skip stream hides a completely inverted jump: the relative squared error
of the full state is at most `ε`, although the jump itself has the wrong sign everywhere. -/
theorem skip_stream_mse_illusion {d : ℕ} {ε : ℝ} {u Δ : Fin d → ℝ} (hε : 0 < ε)
    (horth : u ⬝ᵥ Δ = 0) (hdom : (4 / ε - 1) * l2norm Δ ^ 2 ≤ l2norm u ^ 2) :
    l2norm ((u + -Δ) - (u + Δ)) ^ 2 ≤ ε * l2norm (u + Δ) ^ 2 := by
      rw [skip_inverted_sq]
      nlinarith [skip_inverted_sq Δ Δ, l2norm_add_sq_of_orthogonal horth, four_le_of_dominant hε hdom]

private lemma witness_orthogonal : ![(20 : ℝ), 0] ⬝ᵥ ![(0 : ℝ), 1] = 0 := by norm_num

private lemma witness_jump_pos : 0 < l2norm ![(0 : ℝ), 1] := by
  rw [l2norm_eq_norm ![0, 1]]
  simp

private lemma witness_dominant :
    (4 / (1 / 100) - 1) * l2norm ![(0 : ℝ), 1] ^ 2 ≤ l2norm ![(20 : ℝ), 0] ^ 2 := by norm_num [l2norm]

/-- The premises of `skip_stream_mse_illusion` hold together with a nonzero jump at `ε = 1/100`. -/
theorem skip_stream_illusion_witness :
    ∃ u Δ : Fin 2 → ℝ, 0 < l2norm Δ ∧ u ⬝ᵥ Δ = 0 ∧
      (4 / (1 / 100) - 1) * l2norm Δ ^ 2 ≤ l2norm u ^ 2 := by exact ⟨_, _, witness_jump_pos, witness_orthogonal, witness_dominant⟩

/-- Output of a block repaired by a factorized map: translator `T`, then projection `Wdown`. -/
def repairedDelta {d m e : ℕ} (Wdown : Matrix (Fin d) (Fin m) ℝ) (T : Matrix (Fin m) (Fin e) ℝ)
    (z : Fin e → ℝ) : Fin d → ℝ := Wdown *ᵥ (T *ᵥ z)

private lemma repairedDelta_zero_left {d m e : ℕ} (T : Matrix (Fin m) (Fin e) ℝ) (z : Fin e → ℝ) :
    repairedDelta (0 : Matrix (Fin d) (Fin m) ℝ) T z = 0 := by exact zero_mulVec _

private lemma repairedDelta_zero_right {d m e : ℕ} (W : Matrix (Fin d) (Fin m) ℝ) (z : Fin e → ℝ) :
    repairedDelta W (0 : Matrix (Fin m) (Fin e) ℝ) z = 0 := by simp [repairedDelta]

/-- If one factor is zero, no change of the other one alters the output. -/
theorem joint_factor_zero_stationary_trap {d m e : ℕ} (z : Fin e → ℝ) :
    (∀ T : Matrix (Fin m) (Fin e) ℝ, repairedDelta (0 : Matrix (Fin d) (Fin m) ℝ) T z = 0) ∧
      ∀ W : Matrix (Fin d) (Fin m) ℝ, repairedDelta W (0 : Matrix (Fin m) (Fin e) ℝ) z = 0 := by exact ⟨fun T => repairedDelta_zero_left T z, fun W => repairedDelta_zero_right W z⟩

private lemma repairedDelta_smul_left {d m e : ℕ} (W : Matrix (Fin d) (Fin m) ℝ)
    (T : Matrix (Fin m) (Fin e) ℝ) (z : Fin e → ℝ) (t : ℝ) :
    repairedDelta (t • W) T z = t • repairedDelta W T z := by exact smul_mulVec t W _

private lemma mulVec_smul_factor {m e : ℕ} (T : Matrix (Fin m) (Fin e) ℝ) (z : Fin e → ℝ) (t : ℝ) :
    (t • T) *ᵥ z = t • (T *ᵥ z) := by exact smul_mulVec t T z

private lemma mulVec_smul_input {d m : ℕ} (W : Matrix (Fin d) (Fin m) ℝ) (v : Fin m → ℝ) (t : ℝ) :
    W *ᵥ (t • v) = t • (W *ᵥ v) := by exact mulVec_smul W t v

private lemma repairedDelta_smul_right {d m e : ℕ} (W : Matrix (Fin d) (Fin m) ℝ)
    (T : Matrix (Fin m) (Fin e) ℝ) (z : Fin e → ℝ) (t : ℝ) :
    repairedDelta W (t • T) z = t • repairedDelta W T z := by simp only [repairedDelta, mulVec_smul_factor, mulVec_smul_input]

private lemma smul_smul_sq {d : ℕ} (v : Fin d → ℝ) (t : ℝ) : t • t • v = t ^ 2 • v := by
  funext x
  simp
  ring

private lemma repairedDelta_smul {d m e : ℕ} (W : Matrix (Fin d) (Fin m) ℝ) (T : Matrix (Fin m) (Fin e) ℝ)
    (z : Fin e → ℝ) (t : ℝ) : repairedDelta (t • W) (t • T) z = t ^ 2 • repairedDelta W T z := by simp only [repairedDelta_smul_left, repairedDelta_smul_right, smul_smul_sq]

private lemma dot_sub_self {d : ℕ} (a y : Fin d → ℝ) :
    (a - y) ⬝ᵥ (a - y) = a ⬝ᵥ a - 2 * (a ⬝ᵥ y) + y ⬝ᵥ y := by
      simp only [dotProduct_sub, sub_dotProduct]
      simp only [dotProduct_comm] at *
      ring1

private lemma dot_smul_self {d : ℕ} (v : Fin d → ℝ) (c : ℝ) : (c • v) ⬝ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ v) := by
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring1

private lemma dot_smul_left {d : ℕ} (v y : Fin d → ℝ) (c : ℝ) : (c • v) ⬝ᵥ y = c * (v ⬝ᵥ y) := by exact smul_dotProduct c v y

private lemma l2norm_sub_sq {d : ℕ} (a y : Fin d → ℝ) :
    l2norm (a - y) ^ 2 = a ⬝ᵥ a - 2 * (a ⬝ᵥ y) + y ⬝ᵥ y := by simp only [l2norm_sq, dot_sub_self]

private lemma l2norm_smul_sub_sq {d : ℕ} (v y : Fin d → ℝ) (c : ℝ) :
    l2norm (c • v - y) ^ 2 = c ^ 2 * (v ⬝ᵥ v) - 2 * (c * (v ⬝ᵥ y)) + y ⬝ᵥ y := by
      rw [← dot_smul_self]
      simp only [l2norm_sub_sq, dot_smul_left]

private lemma loss_along_ray {d : ℕ} (v y : Fin d → ℝ) (t : ℝ) :
    l2norm (t ^ 2 • v - y) ^ 2 = t ^ 4 * (v ⬝ᵥ v) - 2 * t ^ 2 * (v ⬝ᵥ y) + y ⬝ᵥ y := by rw [l2norm_smul_sub_sq]; ring

private lemma deriv_value_zero {f : ℝ → ℝ} {c : ℝ} (hc : c = 0) (h : HasDerivAt f c 0) : HasDerivAt f 0 0 := by exact HasDerivAt.congr_deriv ‹_› ‹_›

private lemma pow_four_value : ((4 : ℕ) : ℝ) * 0 ^ (4 - 1) = 0 := by simp [mul_zero]

private lemma pow_four_raw : HasDerivAt (fun t : ℝ => t ^ 4) (((4 : ℕ) : ℝ) * 0 ^ (4 - 1)) 0 := by exact hasDerivAt_pow _ _

private lemma pow_four_base : HasDerivAt (fun t : ℝ => t ^ 4) 0 0 := by exact deriv_value_zero pow_four_value pow_four_raw

private lemma sq_value : ((2 : ℕ) : ℝ) * 0 ^ (2 - 1) = 0 := by simp [mul_zero]

private lemma sq_raw : HasDerivAt (fun t : ℝ => t ^ 2) (((2 : ℕ) : ℝ) * 0 ^ (2 - 1)) 0 := by exact hasDerivAt_pow _ _

private lemma sq_base : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by exact deriv_value_zero sq_value sq_raw

private lemma mul_const_raw {f : ℝ → ℝ} (a : ℝ) (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => f t * a) (0 * a) 0 := by exact HasDerivAt.mul_const h a

private lemma mul_const_zero {f : ℝ → ℝ} (a : ℝ) (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => f t * a) 0 0 := by exact deriv_value_zero (instMulZeroClassOfSemiring.zero_mul a) (mul_const_raw a h)

private lemma const_mul_raw {f : ℝ → ℝ} (a : ℝ) (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => a * f t) (a * 0) 0 := by exact HasDerivAt.const_mul a h

private lemma const_mul_zero {f : ℝ → ℝ} (a : ℝ) (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => a * f t) 0 0 := by exact deriv_value_zero (instMulZeroClassOfSemiring.mul_zero a) (const_mul_raw a h)

private lemma sub_add_const_raw {f g : ℝ → ℝ} (c : ℝ) (hf : HasDerivAt f 0 0) (hg : HasDerivAt g 0 0) :
    HasDerivAt (fun t => f t - g t + c) (0 - 0) 0 := by exact HasDerivAt.add_const c (HasDerivAt.fun_sub hf hg)

private lemma sub_add_const_zero {f g : ℝ → ℝ} (c : ℝ) (hf : HasDerivAt f 0 0) (hg : HasDerivAt g 0 0) :
    HasDerivAt (fun t => f t - g t + c) 0 0 := by exact deriv_value_zero (sub_zero _) (sub_add_const_raw c hf hg)

private lemma pow_four_deriv_zero (a : ℝ) : HasDerivAt (fun t : ℝ => t ^ 4 * a) 0 0 := by exact mul_const_zero a pow_four_base

private lemma sq_deriv_zero (b : ℝ) : HasDerivAt (fun t : ℝ => 2 * t ^ 2 * b) 0 0 := by simp only [mul_const_zero, const_mul_zero, sq_base]

private lemma quartic_deriv_zero (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 4 * a - 2 * t ^ 2 * b + c) 0 0 := by exact sub_add_const_zero c (pow_four_deriv_zero a) (sq_deriv_zero b)

private lemma joint_loss_eq {d m e : ℕ} (W : Matrix (Fin d) (Fin m) ℝ) (T : Matrix (Fin m) (Fin e) ℝ)
    (z : Fin e → ℝ) (y : Fin d → ℝ) :
    (fun t : ℝ => l2norm (repairedDelta (t • W) (t • T) z - y) ^ 2) = fun t : ℝ =>
      t ^ 4 * (repairedDelta W T z ⬝ᵥ repairedDelta W T z) - 2 * t ^ 2 * (repairedDelta W T z ⬝ᵥ y) +
        y ⬝ᵥ y := by simp only [repairedDelta_smul, loss_along_ray]

/-- With both factors zero, the squared loss has derivative `0` in every joint direction `(W, T)`,
for every input `z` and target `y`. Gradient descent on both factors cannot leave this point. -/
theorem joint_factor_loss_stationary {d m e : ℕ} (W : Matrix (Fin d) (Fin m) ℝ)
    (T : Matrix (Fin m) (Fin e) ℝ) (z : Fin e → ℝ) (y : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => l2norm (repairedDelta (t • W) (t • T) z - y) ^ 2) 0 0 := by simp only [joint_loss_eq, quartic_deriv_zero]

/-! ### Overcomplete feature dictionaries behind a linear stitching map -/

private lemma dictionary_ker_ne_bot {d M : ℕ} (hM : d < M) (D : Matrix (Fin d) (Fin M) ℝ) :
    LinearMap.ker D.mulVecLin ≠ ⊥ := by simp_all [LinearMap.ker_ne_bot_of_finrank_lt]

private lemma dictionary_ker_exists {d M : ℕ} (hM : d < M) (D : Matrix (Fin d) (Fin M) ℝ) :
    ∃ v ∈ LinearMap.ker D.mulVecLin, v ≠ 0 := by exact Submodule.exists_mem_ne_zero_of_ne_bot (dictionary_ker_ne_bot hM D)

private lemma mulVec_of_mem_ker {d M : ℕ} (D : Matrix (Fin d) (Fin M) ℝ) (v : Fin M → ℝ)
    (h : v ∈ LinearMap.ker D.mulVecLin) : D *ᵥ v = 0 := by
      funext x
      tauto

private lemma dictionary_nullspace {d M : ℕ} (hM : d < M) (D : Matrix (Fin d) (Fin M) ℝ) :
    ∃ v : Fin M → ℝ, v ≠ 0 ∧ D *ᵥ v = 0 := by
      (
        obtain ⟨v, hw, hw1⟩ := dictionary_ker_exists hM D
        exact ⟨v, hw1, mulVec_of_mem_ker D v hw⟩
      )

private lemma stitched_zero {d M e : ℕ} (T : Matrix (Fin e) (Fin d) ℝ) (D : Matrix (Fin d) (Fin M) ℝ)
    (v : Fin M → ℝ) (h : D *ᵥ v = 0) : (T * D) *ᵥ v = 0 := by
      simp only [← mulVec_mulVec, h]
      simp_all

/-- With more features than dimensions, some nonzero feature combination is mapped to zero by every
linear stitching map at once, whatever the target dimension `e`. -/
theorem superposition_linear_stitching_nullspace {d M : ℕ} (hM : d < M)
    (D : Matrix (Fin d) (Fin M) ℝ) :
    ∃ v : Fin M → ℝ, v ≠ 0 ∧ ∀ (e : ℕ) (T : Matrix (Fin e) (Fin d) ℝ), (T * D) *ᵥ v = 0 := by
      (
        obtain ⟨v, hw, hw1⟩ := dictionary_nullspace hM D
        exact ⟨v, hw, fun e T => stitched_zero T D v hw1⟩
      )

end PlatonicRep.ProtocolAndSuperposition
