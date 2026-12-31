-- SPDX-License-Identifier: MIT
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import SageAudit.Basic

/-!
# Breakthroughs
Scalar and real-coordinate tests for 20749928. See the v2 modules for object-level results.
-/

namespace SageAudit.Breakthroughs

/-! ## Breakthrough 3: First-Principles 3-Qubit Monogamy Impossibility & 4-Qubit Rescue (§12.2) -/

/-- Arithmetic refutation of §12.2 weak-field table (p. 55): CKW budget is `-1.9801 < 0`
and simultaneous `S_02 = S_03 = 2√2` gives `S_02² + S_03² = 16 > 8` (violating Toner–Verstraete). -/
theorem sec12_2_page55_ckw_negative :
    (1.0 : ℝ) ^ 2 - (0.990 ^ 2 + 1.0 ^ 2 + 1.0 ^ 2) = -1.9801 := by norm_num

theorem sec12_2_page55_toner_verstraete_violated :
    (2 * Real.sqrt 2) ^ 2 + (2 * Real.sqrt 2) ^ 2 = 16 ∧ (16 : ℝ) > 8 := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · norm_num

/-- Helper: vanishing sum of two real squares forces both terms to vanish. -/
lemma sum_two_sq_eq_zero (u v : ℝ) (h : u ^ 2 + v ^ 2 = 0) :
    u = 0 ∧ v = 0 := by
      refine ⟨?_, ?_⟩
      · nlinarith
      · nlinarith

/-- In a normalized 3-qubit state with `8` real amplitudes, `normSq = 1` and `E_zz(0,2) = -1`
force all four parallel-spin amplitudes on `(q₀, q₂)` to vanish! -/
lemma singlet_parallel_amps_zero
    (a000 a001 a010 a011 a100 a101 a110 a111 : ℝ)
    (hnorm : a000 ^ 2 + a001 ^ 2 + a010 ^ 2 + a011 ^ 2 +
             a100 ^ 2 + a101 ^ 2 + a110 ^ 2 + a111 ^ 2 = 1)
    (hzz : a000 ^ 2 - a001 ^ 2 + a010 ^ 2 - a011 ^ 2 -
           a100 ^ 2 + a101 ^ 2 - a110 ^ 2 + a111 ^ 2 = -1) :
    a000 = 0 ∧ a010 = 0 ∧ a101 = 0 ∧ a111 = 0 := by
      refine ⟨?_, ?_⟩
      · nlinarith
      · refine ⟨?_, ?_⟩
        · nlinarith
        · refine ⟨?_, ?_⟩
          · nlinarith
          · nlinarith

/-- Once parallel amplitudes vanish, `normSq = 1` and `E_xx(0,2) = -1` yield
`(a001 + a100)² + (a011 + a110)² = 0`, forcing `a100 = -a001` and `a110 = -a011`! -/
lemma singlet_antiparallel_amps_opposite
    (a001 a011 a100 a110 : ℝ)
    (hnorm : a001 ^ 2 + a011 ^ 2 + a100 ^ 2 + a110 ^ 2 = 1)
    (hxx : 2 * (a001 * a100 + a011 * a110) = -1) :
    a100 = -a001 ∧ a110 = -a011 := by
  have hsq : (a001 + a100) ^ 2 + (a011 + a110) ^ 2 = 0 := by linarith
  obtain ⟨hu, hv⟩ := sum_two_sq_eq_zero (a001 + a100) (a011 + a110) hsq
  constructor <;> linarith

/-- Real pure amplitudes, unit norm, ZZ = XX = −1. The final observable is diagonal and real. -/
theorem singlet_monogamy_zero_third_qubit_correlations
    (a000 a001 a010 a011 a100 a101 a110 a111 m0 m1 : ℝ)
    (hnorm : a000 ^ 2 + a001 ^ 2 + a010 ^ 2 + a011 ^ 2 +
             a100 ^ 2 + a101 ^ 2 + a110 ^ 2 + a111 ^ 2 = 1)
    (hzz : a000 ^ 2 - a001 ^ 2 + a010 ^ 2 - a011 ^ 2 -
           a100 ^ 2 + a101 ^ 2 - a110 ^ 2 + a111 ^ 2 = -1)
    (hxx : 2 * (a000 * a101 + a001 * a100 + a010 * a111 + a011 * a110) = -1) :
    (a000 ^ 2 + a001 ^ 2 - a010 ^ 2 - a011 ^ 2 -
     a100 ^ 2 - a101 ^ 2 + a110 ^ 2 + a111 ^ 2 = 0) ∧
    (2 * (a000 * a110 + a001 * a111 + a010 * a100 + a011 * a101) = 0) ∧
    (m0 * (a000 ^ 2 + a001 ^ 2 - a100 ^ 2 - a101 ^ 2) +
     m1 * (a010 ^ 2 + a011 ^ 2 - a110 ^ 2 - a111 ^ 2) = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    singlet_parallel_amps_zero a000 a001 a010 a011 a100 a101 a110 a111 hnorm hzz
  subst h1; subst h2; subst h3; subst h4
  have hnorm' : a001 ^ 2 + a011 ^ 2 + a100 ^ 2 + a110 ^ 2 = 1 := by linarith
  have hxx' : 2 * (a001 * a100 + a011 * a110) = -1 := by linarith
  obtain ⟨hs0, hs1⟩ := singlet_antiparallel_amps_opposite a001 a011 a100 a110 hnorm' hxx'
  subst hs0; subst hs1
  refine ⟨by ring, by ring, by ring⟩

/-- Algebraic consistency check with two zero visibilities stipulated. See Twins for the partial traces. -/
theorem valid_4qubit_parallel_singlets_ckw_and_closure (g0 g1 g2 g3 : ℝ) :
    let V02 := Real.exp (-2 * (g0 + g2))
    let V13 := Real.exp (-2 * (g1 + g3))
    let V01 := (0 : ℝ)
    let V03 := (0 : ℝ)
    V02 ^ 2 - (V01 ^ 2 + V02 ^ 2 + V03 ^ 2) = 0 ∧
    V02 * V13 = Real.exp (-2 * (g0 + g1 + g2 + g3)) := by
  dsimp
  refine ⟨by ring, ?_⟩
  rw [← Real.exp_add]
  congr 1
  ring

/-! ## Breakthrough 4: Two-Way Refutation & Rescue of §10.3(д) (`r = rank_Choi - 1 = K - 1`) -/

/-- Any rank-1 two-qubit product state `C_{ab} = u_a v_b` has determinant `0` (Schmidt rank 1). -/
lemma product_det_zero (u0 u1 v0 v1 : ℝ) :
    (u0 * v0) * (u1 * v1) - (u0 * v1) * (u1 * v0) = 0 := by linarith

/-- Integer linear independence of 1 and √2. No state or orbit is quantified here. -/
theorem product_state_2d_kronecker_torus (p q : ℤ)
    (hpq : (p : ℝ) * 1 + (q : ℝ) * Real.sqrt 2 = 0) :
    p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq
    have hp0 : (p : ℝ) = 0 := by simpa using hpq
    exact ⟨Int.cast_eq_zero.mp hp0, rfl⟩
  · exfalso
    have hq_ne : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hrat : (( -(p : ℚ) / (q : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      field_simp [hq_ne]
      linarith
    exact irrational_sqrt_two ⟨-(p : ℚ) / (q : ℚ), hrat⟩

/-- A real two-by-two coefficient pattern with nonzero determinant cannot factor as a product. -/
theorem singlet_not_product_yet_exchange_eigenstate (s : ℝ) (hs : s ^ 2 = 1 / 2) :
    0 * 0 - s * (-s) = 1 / 2 ∧
    (¬ ∃ u0 u1 v0 v1 : ℝ,
      u0 * v0 = 0 ∧ u0 * v1 = s ∧ u1 * v0 = -s ∧ u1 * v1 = 0) := by
        refine ⟨?_, ?_⟩
        · linarith
        · intro h
          obtain ⟨u0, hw⟩ := h
          obtain ⟨u1, hww⟩ := hw
          obtain ⟨v0, hwww⟩ := hww
          obtain ⟨v1, hwwww⟩ := hwww
          obtain ⟨hwwwwa, hwwwwb⟩ := hwwww
          obtain ⟨hwwwwba, hwwwwbb⟩ := hwwwwb
          subst hwwwwba
          obtain ⟨hwwwwbba, hwwwwbbb⟩ := hwwwwbb
          grind (splits := 4) (ematch := 3)

/-- Support count for a real diagonal array. Counting distinct spectral values requires an energy map. -/
theorem schmidt_aligned_energy_count_eq_schmidt_rank {d : ℕ} (c : Fin d → ℝ) :
    let C : Fin d × Fin d → ℝ := fun p => if p.1 = p.2 then c p.1 else 0
    (Finset.univ.filter (fun p : Fin d × Fin d => C p ≠ 0)).card =
      (Finset.univ.filter (fun i : Fin d => c i ≠ 0)).card := by
  intro C
  apply Finset.card_bij (fun (p : Fin d × Fin d) _ => p.1)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, C] at hp ⊢
    split_ifs at hp with h
    · exact hp
    · exact False.elim (hp rfl)
  · intro p1 hp1 p2 hp2 (heq : p1.1 = p2.1)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, C] at hp1 hp2
    have h1 : p1.1 = p1.2 := by by_contra h; simp [h] at hp1
    have h2 : p2.1 = p2.2 := by by_contra h; simp [h] at hp2
    exact Prod.ext heq (by rw [← h1, ← h2, heq])
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨(i, i), by simp [C, hi], rfl⟩

/-! ## Breakthrough 5: Background-Free Orthogonal Null Experiment & Correlation Sign-Flip (§7.1.3) -/

/-- Signed-frame spin correlation `E(V) = -(c_A c_B + V s_A s_B)` (§7.1.3 p. 20). -/
def tidalSpinCorr (cA sA cB sB V : ℝ) : ℝ :=
  -(cA * cB + V * sA * sB)

/-- Explicit Pythagorean orthogonal witness `(3/5, 4/5) ⊥ (4/5, -3/5)` where flat QM gives `0`
and dephased tidal readout gives `-12/25`! -/
theorem pythagorean_orthogonal_witness :
    (3 / 5 : ℝ) ^ 2 + (4 / 5) ^ 2 = 1 ∧
    (4 / 5 : ℝ) ^ 2 + (-3 / 5) ^ 2 = 1 ∧
    tidalSpinCorr (3 / 5) (4 / 5) (4 / 5) (-3 / 5) 1 = 0 ∧
    tidalSpinCorr (3 / 5) (4 / 5) (4 / 5) (-3 / 5) 0 = -12 / 25 := by
      refine ⟨?_, ?_⟩
      · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · refine ⟨?_, ?_⟩
          · (simp only [SageAudit.Breakthroughs.tidalSpinCorr]; ring1)
          · (simp only [SageAudit.Breakthroughs.tidalSpinCorr]; ring1)

/-- Refutation of naive intuition that dephasing `0 ≤ V ≤ 1` always weakens `|E|`. -/
theorem naive_decoherence_weakens_abs_corr_refuted :
    ¬ (∀ (cA sA cB sB V : ℝ),
        cA ^ 2 + sA ^ 2 = 1 → cB ^ 2 + sB ^ 2 = 1 → 0 ≤ V → V ≤ 1 →
        |tidalSpinCorr cA sA cB sB V| ≤ |tidalSpinCorr cA sA cB sB 1|) := by
  intro h
  have hce := h (3 / 5) (4 / 5) (4 / 5) (-3 / 5) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold tidalSpinCorr at hce
  norm_num at hce

/-- Helper circle identity: orthogonal unit vectors `(cA, sA) ⊥ (cB, sB)` satisfy `cA² + cB² = 1`. -/
lemma orthogonal_unit_circles_cos_sum (cA sA cB sB : ℝ)
    (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1)
    (horth : cA * cB + sA * sB = 0) :
    cA ^ 2 + cB ^ 2 = 1 := by grind (splits := 4) (ematch := 3)

/-- Helper bounds: `cA² + cB² = 1` implies `-1/2 ≤ cA * cB` and `cA * cB ≤ 1/2`, hence `|cA * cB| ≤ 1/2`. -/
lemma mul_le_half_of_sq_sum_one (cA cB : ℝ) (hsum : cA ^ 2 + cB ^ 2 = 1) :
    cA * cB ≤ 1 / 2 := by (field_simp; nlinarith [sq_nonneg (cA - cB)])

lemma neg_half_le_mul_of_sq_sum_one (cA cB : ℝ) (hsum : cA ^ 2 + cB ^ 2 = 1) :
    -(1 / 2 : ℝ) ≤ cA * cB := by (field_simp; nlinarith [sq_nonneg (cA - 1), sq_nonneg (cB - 1), sq_nonneg (cA + cB)])

lemma abs_mul_le_half_of_sq_sum_one (cA cB : ℝ) (hsum : cA ^ 2 + cB ^ 2 = 1) :
    |cA * cB| ≤ 1 / 2 :=
  abs_le.mpr ⟨neg_half_le_mul_of_sq_sum_one cA cB hsum, mul_le_half_of_sq_sum_one cA cB hsum⟩

/-- Orthogonal unit directions give a zero at V = 1 and an absolute bound (1 − V)/2. -/
theorem orthogonal_null_experiment_theorem (cA sA cB sB V : ℝ)
    (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1)
    (horth : cA * cB + sA * sB = 0) (hV0 : 0 ≤ V) (hV1 : V ≤ 1) :
    tidalSpinCorr cA sA cB sB 1 = 0 ∧
    tidalSpinCorr cA sA cB sB V = -(1 - V) * (cA * cB) ∧
    |tidalSpinCorr cA sA cB sB V| ≤ (1 - V) / 2 := by
  have hsum := orthogonal_unit_circles_cos_sum cA sA cB sB hA hB horth
  have hhalf := abs_mul_le_half_of_sq_sum_one cA cB hsum
  have hsig : tidalSpinCorr cA sA cB sB V = -(1 - V) * (cA * cB) := by
    unfold tidalSpinCorr; nlinarith [horth]
  refine ⟨by unfold tidalSpinCorr; linarith, hsig, ?_⟩
  rw [hsig, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
  nlinarith

/-- Helper: when `0 < u` and `u + v < 0`, the ratio `w = -u / v` satisfies `0 < w < 1` and `u + w * v = 0`. -/
lemma neg_div_pos_lt_one (u v : ℝ) (hu : 0 < u) (huv : u + v < 0) :
    0 < -u / v ∧ -u / v < 1 ∧ u + (-u / v) * v = 0 := by
      refine ⟨?_, ?_⟩
      · (apply _root_.div_pos_of_neg_of_neg <;> linarith)
      · refine ⟨?_, ?_⟩
        ·  exact (div_lt_one_of_neg (by linarith)).mpr (by linarith)
        · grind (splits := 4) (ematch := 3)

/-- Endpoint signs and an interior zero for the real affine correlation. -/
theorem tidal_sign_flip_phase_boundary (cA sA cB sB : ℝ)
    (hcc : 0 < cA * cB) (hobt : cA * cB + sA * sB < 0) :
    let V_flip := -(cA * cB) / (sA * sB)
    0 < tidalSpinCorr cA sA cB sB 1 ∧
    tidalSpinCorr cA sA cB sB 0 < 0 ∧
    0 < V_flip ∧ V_flip < 1 ∧
    tidalSpinCorr cA sA cB sB V_flip = 0 := by
  intro V_flip
  obtain ⟨hpos, hlt1, hzero⟩ := neg_div_pos_lt_one (cA * cB) (sA * sB) hcc hobt
  unfold tidalSpinCorr
  exact ⟨by linarith, by linarith, hpos, hlt1, by dsimp [V_flip]; linarith⟩

end SageAudit.Breakthroughs
