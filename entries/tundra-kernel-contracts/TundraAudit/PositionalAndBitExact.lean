-- SPDX-License-Identifier: MIT
import TundraAudit.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.SubGaussian

noncomputable section
namespace TundraAudit.Positional

/-! ### Orthogonal blocks and rounding grids -/

abbrev rot2 (c s : ℝ) (x : ℝ × ℝ) := (c*x.1 - s*x.2, s*x.1 + c*x.2)
abbrev dot2 (x y : ℝ × ℝ) := x.1*y.1 + x.2*y.2

private lemma norm_unit (c s x y : ℝ) (h : c^2+s^2=1) :
    (c*x-s*y)^2+(s*x+c*y)^2 = x^2+y^2 := by linear_combination x ^ 2 * h + y ^ 2 * h

theorem rot2_norm_sq (c s : ℝ) (x : ℝ × ℝ) (h : c^2+s^2=1) :
    (rot2 c s x).1^2 + (rot2 c s x).2^2 = x.1^2+x.2^2 := by apply TundraAudit.Positional.norm_unit; assumption

theorem rot2_comp (a b c d : ℝ) (x : ℝ × ℝ) :
    rot2 a b (rot2 c d x) = rot2 (a*c-b*d) (b*c+a*d) x := by refine Prod.ext ?_ ?_ <;> ring

theorem rot2_inv_transpose (c s : ℝ) (x : ℝ × ℝ) (h : c^2+s^2=1) :
    rot2 c (-s) (rot2 c s x) = x := by grind (splits := 4) (ematch := 3)

private lemma relative_coords (a b c d x y u v : ℝ) :
    (a*x-b*y)*(c*u-d*v)+(b*x+a*y)*(d*u+c*v) =
    x*((c*a+d*b)*u-(d*a-c*b)*v)+y*((d*a-c*b)*u+(c*a+d*b)*v) := by ring

theorem rope_dot_relative_shift_invariant (a b c d : ℝ) (q k : ℝ × ℝ) :
    dot2 (rot2 a b q) (rot2 c d k) = dot2 q (rot2 (c*a+d*b) (d*a-c*b) k) := by apply TundraAudit.Positional.relative_coords

theorem exact_shift (m n t w : ℝ) : (n+t)*w-(m+t)*w=n*w-m*w := by linarith

theorem rounded_shift (m n t w e f : ℝ) (h : e ≠ f) :
    ((n+t)*w+f)-((m+t)*w+e) ≠ n*w-m*w := by
      intro h1
      grind (splits := 4) (ematch := 3)

theorem centered_turns (x : ℝ) : |x - round x| ≤ 1/2 := by apply _root_.abs_sub_round

theorem reduced_argument (x : ℝ) : 2*|x - round x| ≤ 1 := by linarith [TundraAudit.Positional.centered_turns x]

/-- Ratios in turns, with a conservative reduced spacing of 2⁻²⁴ turns. -/
theorem fp32_phase_ulp_growth_vs_turn_reduction :
    (2:ℝ)^15 / 2^23 = 1/256 ∧ (1:ℝ)/256 = 65536*(1/2^24) ∧
    (2:ℝ)^21 / 2^23 = 4194304*(1/2^24) := by
      refine ⟨?_, ?_⟩
      · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

theorem binade_248k : (2:ℝ)^15 * (2*Real.pi) < 248000 ∧
    248000 < (2:ℝ)^16 * (2*Real.pi) ∧ 0.024 < 2*Real.pi/256 := by
      refine ⟨?_, ?_⟩
      · linarith [Real.pi_lt_d2]
      · refine ⟨?_, ?_⟩
        · linarith [Real.pi_gt_d2]
        · linarith [Real.pi_gt_d2]

/-- At this binade an FP32 grid point is k/64. Both products are
    strictly inside the indicated rounding cells for ω = 7/8 + 1/256. -/
theorem grid_counterexample :
    |(248000:ℝ)*(225/256) - 13950000/64| < 1/128 ∧
    |(248001:ℝ)*(225/256) - 13950056/64| < 1/128 ∧
    (13950056:ℝ)/64 - 13950000/64 ≠ 225/256 := by
      refine ⟨?_, ?_⟩
      · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · intro h
          norm_num at *

/-! ### BF16 truncation and ties to even -/

theorem bf16_to_f32_shift_roundtrip (b : ℕ) :
    b*65536 / 65536 = b ∧ b*65536 % 65536 = 0 := by
      refine ⟨?_, ?_⟩
      · omega
      · omega

abbrev is_f32_nan (u : ℕ) : Prop := u / 8388608 % 256 = 255 ∧ u % 8388608 ≠ 0
abbrev is_bf16_inf (b : ℕ) : Prop := b / 128 % 256 = 255 ∧ b % 128 = 0
abbrev is_bf16_nan (b : ℕ) : Prop := b / 128 % 256 = 255 ∧ b % 128 ≠ 0

theorem bad_nan_interval (u : ℕ) (hu : u < 4294967296) :
    (is_f32_nan u ∧ is_bf16_inf (u/65536)) ↔
    (2139095041 ≤ u ∧ u ≤ 2139160575) ∨ (4286578689 ≤ u ∧ u ≤ 4286644223) := by
      constructor
      · intro h
        obtain ⟨ha, hb⟩ := h
        omega
      · intro h
        refine ⟨?_, ?_⟩
        · omega
        · omega

theorem raw_trunc_turns_131070_nans_into_inf (u : ℕ) (_hu : u < 4294967296)
    (he : u / 8388608 % 256 = 255) (hm : u % 8388608 / 65536 = 0)
    (hl : 1 ≤ u % 8388608 % 65536) :
    is_f32_nan u ∧ is_bf16_inf (u/65536) ∧ ¬is_bf16_nan (u/65536) := by
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · omega
        · intro h
          omega

theorem nan_count : (2139160575-2139095041+1)+(4286644223-4286578689+1) = (131070:ℕ) := by rfl

theorem nan_hi (u : ℕ) (hu : u < 4294967296) (h : is_bf16_inf (u/65536)) :
    u/65536 = 32640 ∨ u/65536 = 65408 := by
      (
        have h_1 := h.left
        have h_2 := h.right
      )
      omega

theorem quiet_guard (b : ℕ) (h : b = 32640 ∨ b = 65408) :
    is_bf16_nan (b ||| 64) := by grind (splits := 4) (ematch := 3)

abbrev trunc16 (v : ℕ) := v / 65536
abbrev rn16 (v : ℕ) := (v + 32767 + ((v / 65536) % 2)) / 65536

theorem trunc_vs_rne_bias_and_mismatch (v : ℕ) (h : v < 131072) :
    (trunc16 v ≠ rn16 v ↔ (32769 ≤ v ∧ v < 65536) ∨ 98304 ≤ v) := by
      constructor
      · intro h1
        grind (splits := 4) (ematch := 3)
      · intro h1 h2
        grind (splits := 4) (ematch := 3)

theorem mismatch_count : (65536-32769)+(131072-98304) = (65535:ℕ) := by rfl

theorem tails_bound (v : ℕ) :
    65536 * trunc16 v ≤ v ∧ v ≤ 65536 * trunc16 v + 65535 ∧
    65536 * rn16 v ≤ v + 32768 ∧ v ≤ 65536 * rn16 v + 32768 := by exact ⟨by (simp only [TundraAudit.Positional.trunc16] at *; omega), by exact ⟨by (simp only [TundraAudit.Positional.trunc16] at *; omega), by exact ⟨by (simp only [TundraAudit.Positional.rn16] at *; omega), by (simp only [TundraAudit.Positional.rn16] at *; omega)⟩⟩⟩

theorem tails_tight : 65535 - 65536 * trunc16 65535 = 65535 ∧
    32768 - 65536 * rn16 32768 = 32768 ∧ (65535:ℕ)^2 > 3*32768^2 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · norm_num

open Finset
abbrev rnPrefix (n : ℕ) : ℤ := ↑(n - 32769) + (↑(n - 98304) : ℤ)
abbrev trPrefix (n : ℕ) : ℤ := ↑(n - 65536)

private lemma rn_step : ∀ i < 131072,
    (rn16 i : ℤ) = rnPrefix (i+1) - rnPrefix i := by grind (splits := 4) (ematch := 3)

private lemma tr_step : ∀ i < 131072,
    (trunc16 i : ℤ) = trPrefix (i+1) - trPrefix i := by grind (splits := 4) (ematch := 3)

private lemma prefix_sum (f F : ℕ → ℤ) (n : ℕ) (h : ∀ i < n, f i = F (i+1) - F i) :
    ∑ i ∈ range n, f i = ∑ i ∈ range n, (F (i+1) - F i) := by exact Finset.sum_congr rfl fun i hi => by exact h i (Finset.mem_range.1 hi)

private lemma telescoping (f F : ℕ → ℤ) (n : ℕ) (h : ∀ i < n, f i = F (i+1) - F i) :
    ∑ i ∈ range n, f i = F n - F 0 := by linarith [TundraAudit.Positional.prefix_sum f F n h, Finset.sum_range_sub F n]

attribute [local aesop safe apply] rn_step tr_step telescoping

theorem rn_total : ∑ i ∈ range 131072, (rn16 i : ℤ) = rnPrefix 131072 - rnPrefix 0 := by
  apply TundraAudit.Positional.telescoping
  intro i h
  exact TundraAudit.Positional.rn_step ‹_› ‹_›

theorem tr_total : ∑ i ∈ range 131072, (trunc16 i : ℤ) = trPrefix 131072 - trPrefix 0 := by
  apply TundraAudit.Positional.telescoping
  intro i h
  exact TundraAudit.Positional.tr_step i h

private lemma signed_totals :
    65536 * (rnPrefix 131072 - rnPrefix 0) - 131072*131071/2 = 0 ∧
    65536 * (trPrefix 131072 - trPrefix 0) - 131072*131071/2 = -65536*65535 := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

attribute [local simp] rn_total tr_total Finset.sum_range_id signed_totals

/-- Aggregated signed errors. The subtrahend is the sum of input codes by Finset.sum_range_id. -/
theorem period_errors :
    65536 * (∑ i ∈ range 131072, (rn16 i : ℤ)) - (131072*131071/2:ℤ) = 0 ∧
    65536 * (∑ i ∈ range 131072, (trunc16 i : ℤ)) - (131072*131071/2:ℤ) = -65536*65535 := by
      refine ⟨?_, ?_⟩
      · simp only [TundraAudit.Positional.signed_totals, TundraAudit.Positional.rn_total]
      · simp only [TundraAudit.Positional.signed_totals, TundraAudit.Positional.tr_total]

/-! ### Exponential tilting and the pre-head certificate -/

variable {V : ℕ}
open Real

theorem weighted_mono (p a b : Fin V → ℝ) (hp : ∀ i, 0 ≤ p i) (h : ∀ i, a i ≤ b i) :
    ∑ i, p i * a i ≤ ∑ i, p i * b i := by exact Finset.sum_le_sum fun i _ => by have p1 := hp i; have p2 := h i; gcongr

theorem weighted_const (p : Fin V → ℝ) (hp : ∑ i, p i = 1) (c : ℝ) :
    ∑ i, p i*c = c := by
      have key : ∑ i : Fin V, (-1 * (p i * c) + c * p i) = (0 : ℝ) := Finset.sum_eq_zero fun i _ => by ring
      have key_sum : ∑ i : Fin V, (-1 * (p i * c) + c * p i) = -1 * ∑ i : Fin V, p i * c + c * ∑ i : Fin V, p i := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)
      linear_combination key_sum - key + c * hp

private lemma jensen_exp (p d : Fin V → ℝ) (s : Set ℝ) (hc : ConvexOn ℝ s exp) (hp : ∀ i ∈ univ, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hd : ∀ i ∈ univ, d i ∈ s) :
    exp (∑ i, p i • d i) ≤ ∑ i, p i • exp (d i) := by apply ConvexOn.map_sum_le <;> assumption

theorem log_lower (z m : ℝ) (hz : 0 < z) (h : exp m ≤ z) : m ≤ log z := by
  exact (Real.le_log_iff_exp_le hz).mpr h

theorem log_upper (z M : ℝ) (hz : 0 < z) (h : z ≤ exp M) : log z ≤ M := by
  exact (Real.log_le_iff_le_exp hz).mpr h

theorem softmax_shift (x c z : ℝ) :
    exp (x+c) / (z * exp c) = exp x / z := by
      rw [Real.exp_add]
      simp [_root_.mul_div_mul_right]

theorem kld_shift (z a c : ℝ) (hz : z ≠ 0) :
    log (z * exp c) - (a+c) = log z - a := by
      have := @Real.log_mul
      aesop (add safe Real.log_mul)

theorem kld_le_logit_span (L a m M : ℝ) (hl : a ≤ L) (hu : L ≤ M) (ha : m ≤ a) :
    0 ≤ L-a ∧ L-a ≤ M-m := by
      refine ⟨?_, ?_⟩
      · linarith
      · linarith

theorem kld_quadratic_envelope (L a m M ε : ℝ) (he : -ε ≤ m) (hf : M ≤ ε)
    (hb : L-a ≤ (M-m)^2/8) (hm : m ≤ M) : L-a ≤ ε^2/2 := by nlinarith

private lemma abs_projection (w h : Fin V → ℝ) : |∑ j, w j*h j| ≤ ∑ j, |w j*h j| := by apply Finset.abs_sum_le_sum_abs

private lemma term_bound (w h ε : ℝ) (hh : |h| ≤ ε) : |w*h| ≤ |w| * ε := by aesop (add safe _root_.mul_le_mul_of_nonneg_left)

attribute [local aesop safe apply] term_bound

private lemma row_terms (w h : Fin V → ℝ) (ε : ℝ) (hh : ∀ j, |h j| ≤ ε) :
    ∀ j ∈ univ, |w j*h j| ≤ |w j| * ε := by
      intro j h1
      apply TundraAudit.Positional.term_bound
      aesop (add safe TundraAudit.Positional.term_bound)

private lemma row_compare (w h : Fin V → ℝ) (ε : ℝ)
    (ht : ∀ j ∈ univ, |w j*h j| ≤ |w j| * ε) :
    ∑ j, |w j*h j| ≤ ∑ j, |w j| * ε := by exact Finset.sum_le_sum fun j hj => by exact ht j hj

attribute [local aesop safe apply] row_compare row_terms

theorem row_bound (w h : Fin V → ℝ) (ε : ℝ) (hh : ∀ j, |h j| ≤ ε) :
    ∑ j, |w j*h j| ≤ ∑ j, |w j| * ε := by
      apply TundraAudit.Positional.row_compare
      intro j h1
      apply TundraAudit.Positional.row_terms <;> assumption

private lemma row_mul (w : Fin V → ℝ) (ε : ℝ) :
    (∑ j, |w j|)*ε = ∑ j, |w j| * ε := by
      have key : ∑ j : Fin V, (|w j| * ε + -ε * |w j|) = (0 : ℝ) := Finset.sum_eq_zero fun j _ => by ring
      have key_sum : ∑ j : Fin V, (|w j| * ε + -ε * |w j|) = ∑ j : Fin V, |w j| * ε + -ε * ∑ j : Fin V, |w j| := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.mul_sum _ _ _).symm)
      linear_combination key_sum - key

attribute [local simp] row_mul
attribute [local aesop safe apply] row_bound abs_projection

private lemma row_finish (w h : Fin V → ℝ) (ε : ℝ)
    (hu : ∑ j, |w j*h j| ≤ ∑ j, |w j| * ε) :
    |∑ j, w j*h j| ≤ (∑ j, |w j|)*ε := by
      rw [TundraAudit.Positional.row_mul]
      rw [← TundraAudit.Positional.row_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      aesop (add safe TundraAudit.Positional.abs_projection)

theorem hidden_to_logit (w h : Fin V → ℝ) (ε : ℝ) (hh : ∀ j, |h j| ≤ ε) :
    |∑ j, w j*h j| ≤ (∑ j, |w j|)*ε := by exact TundraAudit.Positional.row_finish w h ε (TundraAudit.Positional.row_bound w h ε hh)

section Hoeffding
open ProbabilityTheory MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem centered_mgf (X : Ω → ℝ) (a b : ℝ) (hm : AEMeasurable X μ)
    (hb : ∀ᵐ i ∂μ, X i ∈ Set.Icc a b) :
    HasSubgaussianMGF (fun i => X i - ∫ x, X x ∂μ) ((‖b-a‖₊ / 2)^2) μ := by exact ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc ‹_› ‹_›

attribute [local aesop safe apply] centered_mgf

/-- At one the centered cumulant is the KL of the exponential tilt. -/
theorem centered_kl (X : Ω → ℝ) (a b : ℝ) (hm : AEMeasurable X μ)
    (hb : ∀ᵐ i ∂μ, X i ∈ Set.Icc a b) :
    cgf (fun i => X i - ∫ x, X x ∂μ) μ 1 ≤ (↑((‖b-a‖₊ / 2)^2 : ℝ≥0) : ℝ) * (1:ℝ)^2 / 2 := by exact ProbabilityTheory.HasSubgaussianMGF.cgf_le (TundraAudit.Positional.centered_mgf X a b hm hb) 1
end Hoeffding

theorem partition_shift (x : Fin V → ℝ) (c : ℝ) :
    ∑ i, exp (x i+c) = (∑ i, exp (x i))*exp c := by simp only [Finset.sum_mul, Real.exp_add]

theorem mean_shift (p d : Fin V → ℝ) (hs : ∑ i, p i = 1) (c : ℝ) :
    ∑ i, p i*(d i+c) = (∑ i, p i*d i)+c := by
      have key : ∑ i : Fin V, (p i * d i + (-1 * (p i * (d i + c)) + c * p i)) = (0 : ℝ) := Finset.sum_eq_zero fun i _ => by ring
      have key_sum : ∑ i : Fin V, (p i * d i + (-1 * (p i * (d i + c)) + c * p i)) = ∑ i : Fin V, p i * d i + (-1 * ∑ i : Fin V, p i * (d i + c) + c * ∑ i : Fin V, p i) := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)))
      linear_combination key_sum - key + c * hs

private lemma moment_mono (p d : Fin V → ℝ) (hp : ∀ i, 0 ≤ p i) (M : ℝ) (h : ∀ i, d i ≤ M) :
    ∑ i, p i * exp (d i) ≤ ∑ i, p i * exp M := by exact Finset.sum_le_sum fun i _ => by have p1 := hp i; have p2 := h i; have p3 := Real.add_one_le_exp (d i); have p4 := Real.exp_pos (d i); have p5 := Real.add_one_le_exp M; have p6 := Real.exp_pos M; gcongr

private lemma mean_mono (p d : Fin V → ℝ) (hp : ∀ i, 0 ≤ p i) (m : ℝ) (h : ∀ i, m ≤ d i) :
    ∑ i, p i * m ≤ ∑ i, p i * d i := by exact Finset.sum_le_sum fun i _ => by have p1 := hp i; have p2 := h i; gcongr

theorem mean_lower (p d : Fin V → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (m : ℝ) (h : ∀ i, m ≤ d i) : m ≤ ∑ i, p i * d i := by
      have key : (0 : ℝ) ≤ ∑ i : Fin V, (p i * d i + -m * p i) := Finset.sum_nonneg fun i _ => by have p1 := hp i; have p2 := h i; nlinarith [sq_nonneg (p i - d i)]
      have key_sum : ∑ i : Fin V, (p i * d i + -m * p i) = ∑ i : Fin V, p i * d i + -m * ∑ i : Fin V, p i := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.mul_sum _ _ _).symm)
      linear_combination key + key_sum + -m * hs

private lemma exp_const (p : Fin V → ℝ) (hs : ∑ i, p i = 1) (M : ℝ) :
    ∑ i, p i * exp M = exp M := by
      have key : ∑ i : Fin V, (-1 * (p i * rexp M) + rexp M * p i) = (0 : ℝ) := Finset.sum_eq_zero fun i _ => by ring
      have key_sum : ∑ i : Fin V, (-1 * (p i * rexp M) + rexp M * p i) = -1 * ∑ i : Fin V, p i * rexp M + rexp M * ∑ i : Fin V, p i := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)
      linear_combination key_sum - key + rexp M * hs

attribute [local aesop safe apply] moment_mono
attribute [local simp] exp_const

theorem moment_upper (p d : Fin V → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (M : ℝ) (h : ∀ i, d i ≤ M) : ∑ i, p i * exp (d i) ≤ exp M := by linarith [TundraAudit.Positional.exp_const p hs M, TundraAudit.Positional.moment_mono p d hp M h]

theorem partition_upper (p d : Fin V → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (M : ℝ) (h : ∀ i, d i ≤ M) (hz : 0 < ∑ i, p i * exp (d i)) :
    log (∑ i, p i * exp (d i)) ≤ M := by exact TundraAudit.Positional.log_upper (∑ i, p i * rexp (d i)) M hz (TundraAudit.Positional.moment_upper p d hp hs M h)

attribute [local aesop safe apply] convexOn_exp

theorem exp_mean (p d : Fin V → ℝ) (hp : ∀ i ∈ univ, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    exp (∑ i, p i * d i) ≤ ∑ i, p i * exp (d i) := by aesop (add safe TundraAudit.Positional.jensen_exp)

attribute [local aesop safe apply] exp_mean

theorem mean_log (p d : Fin V → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hz : 0 < ∑ i, p i * exp (d i)) :
    ∑ i, p i * d i ≤ log (∑ i, p i * exp (d i)) := by aesop (add safe TundraAudit.Positional.log_lower)

theorem partition_positive (p d : Fin V → ℝ) (hp : ∀ i ∈ univ, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    0 < ∑ i, p i * exp (d i) := by exact lt_of_lt_of_le (Real.exp_pos (∑ i, p i * d i)) (TundraAudit.Positional.exp_mean p d hp hs)

attribute [local aesop safe apply] mean_log mean_lower partition_upper kld_le_logit_span

theorem finite_kld (p d : Fin V → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (m M : ℝ) (hl : ∀ i, m ≤ d i) (hu : ∀ i, d i ≤ M) (hz : 0 < ∑ i, p i * exp (d i)) :
    0 ≤ log (∑ i, p i * exp (d i)) - ∑ i, p i*d i ∧
    log (∑ i, p i * exp (d i)) - (∑ i, p i*d i) ≤ M-m := by
      refine ⟨?_, ?_⟩
      · linarith [TundraAudit.Positional.mean_log p d hp hs hz, TundraAudit.Positional.partition_upper p d hp hs M hu hz, TundraAudit.Positional.mean_lower p d hp hs m hl]
      · linarith [TundraAudit.Positional.mean_log p d hp hs hz, TundraAudit.Positional.partition_upper p d hp hs M hu hz, TundraAudit.Positional.mean_lower p d hp hs m hl]

end TundraAudit.Positional
end
