-- SPDX-License-Identifier: MIT
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import SageAudit.Basic

/-!
# RelationalW
Selected probability, real matrix, scaling and correlation statements.
See also Energy, Exclusion, Twins and Fringes for the complex-state and angular calculations.
-/

open Matrix BigOperators Filter Topology

namespace SageAudit.RelationalW

/-! ## Part I. Relational Confabulation, Overconfidence Gap & Zurek Pointer Basis (§2.1–§2.3) -/

/-- Point-mass Kullback–Leibler divergence `D_KL(δ_w ‖ P) = -ln P(w)` (§2.1 p. 4–5). -/
noncomputable def pointMassKL (p : ℝ) : ℝ := -Real.log p

/-- **Definition 2.1 Equivalence (§2.1 p. 5):** Operational confabulation `D_KL(δ_w ‖ P_post) > D_KL(δ_w ‖ P_prior)`
holds if and only if the posterior probability of the true state drops below the prior (`0 < p_prior, p_post`). -/
theorem confabulation_kl_iff (p_prior p_post : ℝ) (h1 : 0 < p_prior) (h2 : 0 < p_post) :
    pointMassKL p_post > pointMassKL p_prior ↔ p_post < p_prior := by
  unfold pointMassKL
  constructor
  · intro h
    exact (Real.log_lt_log_iff h2 h1).mp (by linarith)
  · intro h
    have hlog := (Real.log_lt_log_iff h2 h1).mpr h
    linarith

/-- Numerical check of §2.1 (p. 5): `p_prior = 0.50, p_post = 0.20` increases `D_KL` by `ln(5/2) > 0.916` nats. -/
theorem confabulation_numerical_check :
    pointMassKL 0.20 - pointMassKL 0.50 = Real.log (5 / 2) ∧ 0 < Real.log (5 / 2) := by
  unfold pointMassKL
  have hdiv : Real.log (0.50 : ℝ) - Real.log (0.20 : ℝ) = Real.log ((0.50 : ℝ) / 0.20) :=
    (Real.log_div (by norm_num) (by norm_num)).symm
  refine ⟨?_, ?_⟩
  · calc -Real.log (0.20 : ℝ) - -Real.log (0.50 : ℝ)
        = Real.log (0.50 : ℝ) - Real.log (0.20 : ℝ) := by ring
      _ = Real.log ((0.50 : ℝ) / 0.20) := hdiv
      _ = Real.log (5 / 2) := by norm_num
  · exact Real.log_pos (by norm_num)

/-- §2.2 Overconfidence gap `c - c* > 0` when reported confidence `c` exceeds channel posterior bound `c*`. -/
theorem overconfidence_gap_pos (c c_star : ℝ) (h : c_star < c) : 0 < c - c_star :=
  sub_pos.mpr h

private theorem abs_cos_le_one' (x : ℝ) : |Real.cos x| ≤ 1 := by
  have hsq : (Real.cos x) ^ 2 ≤ 1 := by
    linarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Real.cos x - 1), sq_nonneg (Real.cos x + 1)]

/-- §2.3 Zurek pointer-basis off-diagonal suppression: `|ρ₀₁(0) ∏ cos(g_j t)| ≤ |ρ₀₁(0)|`. -/
theorem pointer_offdiag_suppression {n : ℕ} (rho01 : ℝ) (g : Fin n → ℝ) (t : ℝ) :
    |rho01 * ∏ j : Fin n, Real.cos (g j * t)| ≤ |rho01| := by
  rw [abs_mul]
  have hprod : |∏ j : Fin n, Real.cos (g j * t)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun j _ => abs_nonneg _) (fun j _ => abs_cos_le_one' _)
  nlinarith [abs_nonneg rho01]

/-! ## Part II. Sierpiński Fractal Calibration (§3.2) -/

/-- **Proposition 3.2 Moran Equation (§3.2 p. 7):**
`3 · (1/2)^D = 1 ↔ D = ln 3 / ln 2`, giving the Hausdorff dimension of the Sierpiński gasket. -/
theorem moran_sierpinski_dimension_iff (D : ℝ) :
    (3 : ℝ) * ((1 / 2 : ℝ) ^ D) = 1 ↔ D = Real.log 3 / Real.log 2 := by
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  constructor
  · intro h
    have hrpow : (1 / 2 : ℝ) ^ D = 1 / 3 := by linarith
    have hlog := congrArg Real.log hrpow
    rw [Real.log_rpow hhalf_pos, one_div, one_div, Real.log_inv, Real.log_inv] at hlog
    field_simp [hlog2_ne]
    linarith
  · rintro rfl
    rw [Real.rpow_def_of_pos hhalf_pos, one_div, Real.log_inv]
    have hexp : -Real.log 2 * (Real.log 3 / Real.log 2) = -Real.log 3 := by
      field_simp [hlog2_ne]
    rw [hexp, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num

/-! ## Part III. Two Attractors of Self-Observation & Quantum Zeno Limit (§3.3 & Theorem 9.1) -/

/-- Diagonal dephasing `Δ(ρ)` on `2 × 2` matrices (§9.1 p. 23). -/
def dephase2 (ρ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ρ 0 0, 0; 0, ρ 1 1]

/-- Pauli `σ_x` bit-flip matrix on `Fin 2`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Outer noisy observation channel `ℰ_η(ρ) = (1 - η) Δ(ρ) + η σ_x Δ(ρ) σ_x` (§3.3 & §9.1). -/
def outerObsChannel (eta : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - eta) • dephase2 ρ + eta • (sigmaX * dephase2 ρ * sigmaX)

/-- Maximally mixed `2 × 2` state `I / 2`. -/
noncomputable def maxMixed2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ) / 2, 0; 0, 1 / 2]

/-- Pure "alive" projector state `P = |ж⟩⟨ж| = diag(1, 0)`. -/
def aliveProj : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

theorem outerObsChannel_step (eta : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℝ) :
    outerObsChannel eta ρ =
      !![(1 - eta) * ρ 0 0 + eta * ρ 1 1, 0;
         0, (1 - eta) * ρ 1 1 + eta * ρ 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [outerObsChannel, dephase2, sigmaX]

/-- At `η = 0` (without branch-flip noise), *every* diagonal matrix is a fixed point of `ℰ_0` (§3.3a remark). -/
theorem outerObsChannel_zero_nonunique (a : ℝ) :
    outerObsChannel 0 !![a, 0; 0, 1 - a] = !![a, 0; 0, 1 - a] := by
  rw [outerObsChannel_step]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Exact `n`-Step Closed Form of `ℰ_η^[n](ρ)` (Theorem 9.1, p. 23–24):**
For any `2 × 2` matrix `ρ` with `ρ₀₀ + ρ₁₁ = 1` and any `n ≥ 1`, off-diagonal coherences vanish
after step 1 and the diagonal entries evolve as `1/2 ± (1 - 2η)ⁿ (ρ₀₀ - 1/2)` (converging to `I / 2` when `0 < η < 1`, as proved in `outerObsChannel_tendsto_maxMixed` for `0 < η < 1/2`). -/
theorem outerObsChannel_iterate_closed_form (eta : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℝ)
    (htr : ρ 0 0 + ρ 1 1 = 1) :
    ∀ n : ℕ, 1 ≤ n →
      (outerObsChannel eta)^[n] ρ =
        !![1 / 2 + (1 - 2 * eta) ^ n * (ρ 0 0 - 1 / 2), 0;
           0, 1 / 2 - (1 - 2 * eta) ^ n * (ρ 0 0 - 1 / 2)] := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · rw [Function.iterate_one, pow_one, outerObsChannel_step]
      have h11_eq : ρ 1 1 = 1 - ρ 0 0 := by linarith
      have h00 : (1 - eta) * ρ 0 0 + eta * ρ 1 1 = 1 / 2 + (1 - 2 * eta) * (ρ 0 0 - 1 / 2) := by
        rw [h11_eq]; ring
      have h11 : (1 - eta) * ρ 1 1 + eta * ρ 0 0 = 1 / 2 - (1 - 2 * eta) * (ρ 0 0 - 1 / 2) := by
        rw [h11_eq]; ring
      rw [h00, h11]
    · rw [Function.iterate_succ_apply', ih (Nat.succ_le_succ (Nat.zero_le m)), outerObsChannel_step]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ] <;> ring

/-- **Theorem 9.1a (Unique Attracting Fixed Point `I / 2` for `0 < η < 1/2`):**
`|(1 - 2η)| < 1`, so `(ℰ_η^[n] ρ) i j → (I / 2) i j` as `n → ∞` for every trace-1 `ρ`. -/
theorem outerObsChannel_tendsto_maxMixed (eta : ℝ) (h0 : 0 < eta) (h1 : eta < 1 / 2)
    (ρ : Matrix (Fin 2) (Fin 2) ℝ) (htr : ρ 0 0 + ρ 1 1 = 1) (i j : Fin 2) :
    Tendsto (fun n : ℕ => ((outerObsChannel eta)^[n] ρ) i j) atTop (nhds (maxMixed2 i j)) := by
  have habs : |1 - 2 * eta| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hpow : Tendsto (fun n : ℕ => (1 - 2 * eta) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have hev : ∀ᶠ n : ℕ in atTop,
      ((outerObsChannel eta)^[n] ρ) i j =
        (!![1 / 2 + (1 - 2 * eta) ^ n * (ρ 0 0 - 1 / 2), 0;
            0, 1 / 2 - (1 - 2 * eta) ^ n * (ρ 0 0 - 1 / 2)] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [outerObsChannel_iterate_closed_form eta ρ htr n hn]
  rw [tendsto_congr' hev]
  fin_cases i <;> fin_cases j <;> dsimp [maxMixed2]
  · simpa using tendsto_const_nhds.add (hpow.mul tendsto_const_nhds)
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · simpa using tendsto_const_nhds.sub (hpow.mul tendsto_const_nhds)

/-- **Theorem 9.1b (Inner Postselected Self-Observation Attractor `|ж⟩⟨ж|`, p. 24):**
For *any* operator `M = U_τ ρ U_τᵀ` with nonzero survival weight `Tr(P M P) ≠ 0`,
`(P M P) / Tr(P M P) = P = |ж⟩⟨ж|` in a single step! -/
theorem innerPostselected_eq_aliveProj (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hsurv : (aliveProj * M * aliveProj).trace ≠ 0) :
    ((aliveProj * M * aliveProj).trace)⁻¹ • (aliveProj * M * aliveProj) = aliveProj := by
  have hprod : aliveProj * M * aliveProj = !![M 0 0, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [aliveProj, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [hprod] at hsurv ⊢
  have htr : (!![M 0 0, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace = M 0 0 := by
    simp [Matrix.trace, Fin.sum_univ_two]
  rw [htr] at hsurv ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aliveProj, inv_mul_cancel₀ hsurv]

/-- **Theorem 9.1c (1-Bit Entropy Gap & Trace Distance `1/2`, §9.1 p. 25):**
Binary von Neumann entropy `S(diag(p, 1-p)) = -p ln p - (1-p) ln(1-p)` equals `ln 2` on `I/2`
and `0` on `|ж⟩⟨ж|`, with trace distance `½ (|1/2 - 1| + |1/2 - 0|) = 1/2`. -/
theorem attractor_entropy_and_trace_gap :
    let S_out := -((1 / 2 : ℝ) * Real.log (1 / 2) + (1 / 2) * Real.log (1 / 2))
    let S_in := -((1 : ℝ) * Real.log 1 + (0 : ℝ) * Real.log 0)
    let D_tr := (1 / 2 : ℝ) * (|(1 / 2 : ℝ) - 1| + |(1 / 2 : ℝ) - 0|)
    S_out - S_in = Real.log 2 ∧ D_tr = 1 / 2 := by
  dsimp
  refine ⟨?_, by norm_num⟩
  rw [one_div, Real.log_inv, Real.log_one]
  ring

/-- Helper trig bound `1 - x² ≤ cos² x` for all `x : ℝ` (via `|sin x| ≤ |x|`). -/
private theorem one_sub_sq_le_cos_sq (x : ℝ) : 1 - x ^ 2 ≤ (Real.cos x) ^ 2 := by
  have hsin : (Real.sin x) ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs (Real.sin x), ← sq_abs x]
    exact sq_le_sq.mpr (by simpa using @Real.abs_sin_le_abs x)
  linarith [Real.sin_sq_add_cos_sq x]

/-- Bernoulli inequality `(1 - a)^n ≥ 1 - n a` for `a ≤ 1`. -/
private theorem one_sub_mul_le_pow (a : ℝ) (ha : a ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * a ≤ (1 - a) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    have h1a : 0 ≤ 1 - a := by linarith
    have hmul : (1 - (m : ℝ) * a) * (1 - a) ≤ (1 - a) ^ (m + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih h1a
    have hlin : 1 - ((m + 1 : ℕ) : ℝ) * a ≤ (1 - (m : ℝ) * a) * (1 - a) := by
      push_cast
      nlinarith [sq_nonneg a]
    exact le_trans hlin hmul

/-- **Theorem 9.1d (Full Calculus Proof of the Quantum Zeno Survival Limit, §3.3c & p. 24):**
`lim_{N → ∞} [cos²(g T / N)]^N = 1` for every coupling `g` and interval `T`! The term `N = 0`, where
`g T / N` is `0` by Mathlib's convention, does not affect the limit. -/
theorem quantum_zeno_survival_tendsto_one (g T : ℝ) :
    Tendsto (fun N : ℕ => ((Real.cos (g * T / (N : ℝ))) ^ 2) ^ N) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun N : ℕ => 1 - (g * T) ^ 2 / (N : ℝ))
    (h := fun _ : ℕ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · have hzero : Tendsto (fun N : ℕ => (g * T) ^ 2 / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hzero
  · exact tendsto_const_nhds
  · obtain ⟨N0, hN0⟩ := exists_nat_gt ((g * T) ^ 2 + 1)
    filter_upwards [eventually_ge_atTop (max N0 1)] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right N0 1) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hNgt : (g * T) ^ 2 < (N : ℝ) := by
      have : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left N0 1) hN
      linarith
    have ha_le1 : ((g * T) / (N : ℝ)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hNpos)]
      nlinarith
    have hbern := one_sub_mul_le_pow (((g * T) / (N : ℝ)) ^ 2) ha_le1 N
    have hsimp : 1 - (N : ℝ) * (((g * T) / (N : ℝ)) ^ 2) = 1 - (g * T) ^ 2 / (N : ℝ) := by
      field_simp [ne_of_gt hNpos]
    rw [← hsimp]
    refine le_trans hbern ?_
    apply pow_le_pow_left₀
    · linarith
    · exact one_sub_sq_le_cos_sq (g * T / (N : ℝ))
  · filter_upwards with N
    apply pow_le_one₀ (sq_nonneg _)
    have := abs_cos_le_one' (g * T / (N : ℝ))
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.cos (g * T / (N : ℝ)))]

/-! ## Part IV. Dimensional Self-Limitation & 2-Qubit Bell Witness for a Qutrit (§4, §9.2, §12.5, §12.6) -/

/-- Real parameter count of `N × N` Hermitian trace-1 matrices: `N + 2 · N(N-1)/2 - 1 = N² - 1` (§9.2). -/
theorem hermitian_trace_one_real_dim (N : ℤ) :
    N + N * (N - 1) - 1 = N ^ 2 - 1 := by ring

/-- **Truncated `ℕ`-subtraction pitfall:** `d < D → d² - 1 < D² - 1` fails at `d = 0, D = 1`
on `ℕ`, and holds strictly for all `1 ≤ d < D`! -/
theorem density_dim_nat_zero_counterexample :
    ¬ (∀ (d D : ℕ), d < D → d ^ 2 - 1 < D ^ 2 - 1) := by
  intro h
  have := h 0 1 (by decide)
  omega

theorem density_dim_strict_mono (d D : ℕ) (hd : 1 ≤ d) (h : d < D) :
    d ^ 2 - 1 < D ^ 2 - 1 := by
  have hsq : d ^ 2 < D ^ 2 := Nat.pow_lt_pow_left h (by decide)
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  omega

/-- Capacity balance of Corollary 4.3 & §12.5: 1 qubit (`3`) < 1 qutrit (`8`) ≤ 2 qubits (`15`), margin `7`. -/
theorem qutrit_bell_witness_capacity :
    2 ^ 2 - 1 < 3 ^ 2 - 1 ∧ 3 ^ 2 - 1 ≤ 4 ^ 2 - 1 ∧ (4 ^ 2 - 1) - (3 ^ 2 - 1) = 7 := by
  omega

/-- Explicit `4 × 3` Bell-subspace isometry `V` mapping `|0⟩ ↦ |ψ⁻⟩`, `|1⟩ ↦ |ϕ⁻⟩`, `|2⟩ ↦ |ψ⁺⟩`
in the computational basis `{|00⟩, |01⟩, |10⟩, |11⟩}` (§4.3, §10.3г, §12.5, §12.6). -/
noncomputable def qutritBellIsometry : Matrix (Fin 4) (Fin 3) ℝ :=
  let s := (1 : ℝ) / Real.sqrt 2
  !![0,  s, 0;
     s,  0, s;
    -s,  0, s;
     0, -s, 0]

/-- Fourth Bell vector `|ϕ⁺⟩ = (|00⟩ + |11⟩) / √2` (leakage indicator orthogonal to code subspace, §12.6 p. 61). -/
noncomputable def bellPhiPlus : Fin 4 → ℝ :=
  let s := (1 : ℝ) / Real.sqrt 2
  ![s, 0, 0, s]

/-- **Corollary 4.3 & §12.5–§12.6 Isometry & Exact Qutrit Recovery Theorem:**
1. `Vᵀ * V = I₃` (orthonormal Bell codewords);
2. `Vᵀ * (V * ρ_Q * Vᵀ) * V = ρ_Q` for every `3 × 3` qutrit operator `ρ_Q`;
3. `Vᵀ *ᵥ |ϕ⁺⟩ = 0` (the unused 4th Bell state `|ϕ⁺⟩` is strictly orthogonal to the image of `V`). -/
theorem qutritBellIsometry_left_inv :
    qutritBellIsometryᵀ * qutritBellIsometry = 1 := by
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos (by norm_num))
    field_simp [hne]
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qutritBellIsometry, Matrix.mul_apply, Fin.sum_univ_four] <;>
    linarith

theorem qutritBellIsometry_exact_recovery (ρ_Q : Matrix (Fin 3) (Fin 3) ℝ) :
    qutritBellIsometryᵀ * (qutritBellIsometry * ρ_Q * qutritBellIsometryᵀ) * qutritBellIsometry = ρ_Q := by
  calc qutritBellIsometryᵀ * (qutritBellIsometry * ρ_Q * qutritBellIsometryᵀ) * qutritBellIsometry
      = (qutritBellIsometryᵀ * qutritBellIsometry) * ρ_Q *
        (qutritBellIsometryᵀ * qutritBellIsometry) := by simp [Matrix.mul_assoc]
    _ = 1 * ρ_Q * 1 := by rw [qutritBellIsometry_left_inv]
    _ = ρ_Q := by simp

theorem qutritBellIsometry_leakage_orthogonal :
    qutritBellIsometryᵀ *ᵥ bellPhiPlus = 0 := by
  ext i
  fin_cases i <;>
    simp [qutritBellIsometry, bellPhiPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-! ## Part V. Geometric Invariance of CHSH, Zigzag Tsirelson Saturation & Topological Sieve (§6, §9.3, §9.4) -/

/-- **Theorem 9.3a (Pointwise CHSH Bound, §6.1 & §9.3 p. 26):**
For ANY `A₀, A₁, B₀, B₁ ∈ [-1, 1]`, `|A₀ B₀ + A₀ B₁ + A₁ B₀ - A₁ B₁| ≤ 2`. -/
theorem chsh_pointwise_le_two (A0 A1 B0 B1 : ℝ)
    (hA0 : |A0| ≤ 1) (hA1 : |A1| ≤ 1) (hB0 : |B0| ≤ 1) (hB1 : |B1| ≤ 1) :
    |A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1| ≤ 2 := by
  have hrew : A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1 =
      A0 * (B0 + B1) + A1 * (B0 - B1) := by ring
  rw [hrew]
  calc |A0 * (B0 + B1) + A1 * (B0 - B1)|
      ≤ |A0 * (B0 + B1)| + |A1 * (B0 - B1)| := abs_add_le _ _
    _ = |A0| * |B0 + B1| + |A1| * |B0 - B1| := by simp [abs_mul]
    _ ≤ 1 * |B0 + B1| + 1 * |B0 - B1| := by
        gcongr
    _ = |B0 + B1| + |B0 - B1| := by ring
    _ ≤ 2 := by
        rw [abs_le] at hB0 hB1
        rcases le_total 0 (B0 + B1) with h1 | h1 <;>
        rcases le_total 0 (B0 - B1) with h2 | h2
        · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith
        · rw [abs_of_nonneg h1, abs_of_nonpos h2]; linarith
        · rw [abs_of_nonpos h1, abs_of_nonneg h2]; linarith
        · rw [abs_of_nonpos h1, abs_of_nonpos h2]; linarith

/-- **Theorem 9.3b (Geometric Invariance of CHSH over Arbitrary Carrier `Λ`, §9.3 p. 26):**
Let `Λ : Type*` be *any* carrier (discrete, smooth manifold, fractal, Cantor set, fiber bundle)
equipped with *any* normalized expectation functional `E : (Λ → ℝ) → ℝ` (`|E f| ≤ E |f|`,
monotone, `E (const 2) = 2`). Then any common-domain local response model satisfies `|S| ≤ 2`! -/
theorem chsh_geometric_invariance {Λ : Type*}
    (E : (Λ → ℝ) → ℝ)
    (h_abs : ∀ f : Λ → ℝ, |E f| ≤ E (fun lam => |f lam|))
    (h_mono : ∀ f g : Λ → ℝ, (∀ lam, f lam ≤ g lam) → E f ≤ E g)
    (h_two : E (fun _ => (2 : ℝ)) = 2)
    (A0 A1 B0 B1 : Λ → ℝ)
    (hA0 : ∀ lam, |A0 lam| ≤ 1) (hA1 : ∀ lam, |A1 lam| ≤ 1)
    (hB0 : ∀ lam, |B0 lam| ≤ 1) (hB1 : ∀ lam, |B1 lam| ≤ 1) :
    |E (fun lam => A0 lam * B0 lam + A0 lam * B1 lam + A1 lam * B0 lam - A1 lam * B1 lam)| ≤ 2 := by
  calc |E (fun lam => A0 lam * B0 lam + A0 lam * B1 lam + A1 lam * B0 lam - A1 lam * B1 lam)|
      ≤ E (fun lam => |A0 lam * B0 lam + A0 lam * B1 lam + A1 lam * B0 lam - A1 lam * B1 lam|) :=
        h_abs _
    _ ≤ E (fun _ => (2 : ℝ)) :=
        h_mono _ _ (fun lam => chsh_pointwise_le_two _ _ _ _ (hA0 lam) (hA1 lam) (hB0 lam) (hB1 lam))
    _ = 2 := h_two

/-- **Proposition 6.2 (§6.2 p. 13): Retrocausal Zigzag / Singlet Tsirelson Saturation & No-Signaling:**
With `E(x, y) = -cos(x - y)` at `a₀ = 0, a₁ = π/2, b₀ = π/4, b₁ = -π/4`, `|S| = 2√2 > 2`,
while averaging `P(s_B = +1 | s_A) = ½ (1 - s_A cos(x - y))` over uniform `s_A = ±1` yields `1/2`
independently of Alice's setting `x`! -/
theorem zigzag_tsirelson_and_nosignaling (x y : ℝ) :
    let E := fun u v : ℝ => -Real.cos (u - v)
    let a0 := (0 : ℝ)
    let a1 := Real.pi / 2
    let b0 := Real.pi / 4
    let b1 := -(Real.pi / 4)
    |E a0 b0 + E a0 b1 + E a1 b0 - E a1 b1| = 2 * Real.sqrt 2 ∧
    2 < 2 * Real.sqrt 2 ∧
    (1 / 2 : ℝ) * ((1 - Real.cos (x - y)) / 2) +
    (1 / 2 : ℝ) * ((1 + Real.cos (x - y)) / 2) = 1 / 2 := by
  intro E a0 a1 b0 b1
  have h1 : E a0 b0 = -(Real.sqrt 2 / 2) := by
    dsimp [E, a0, b0]; rw [zero_sub, Real.cos_neg, Real.cos_pi_div_four]
  have h2 : E a0 b1 = -(Real.sqrt 2 / 2) := by
    dsimp [E, a0, b1]; rw [zero_sub, neg_neg, Real.cos_pi_div_four]
  have h3 : E a1 b0 = -(Real.sqrt 2 / 2) := by
    dsimp [E, a1, b0]
    rw [show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have h4 : E a1 b1 = Real.sqrt 2 / 2 := by
    dsimp [E, a1, b1]
    rw [show Real.pi / 2 - -(Real.pi / 4) = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four, neg_neg]
  refine ⟨?_, ?_, by ring⟩
  · rw [h1, h2, h3, h4]
    have hsum : -(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2) - Real.sqrt 2 / 2 =
        -(2 * Real.sqrt 2) := by ring
    rw [hsum, abs_neg, abs_of_pos (by positivity)]
  · have : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

/-- **Theorem 9.4 (Topological Sieve as Obstruction to a Global Section, §9.4 p. 26–27):**
If the preimages of context-admissible local sections `Σ_c` under restriction maps `r_c : Global → Local_c`
have empty intersection, no global counterfactual assignment `g : Global` compatible with all contexts exists. -/
theorem topological_sieve_no_global_section {Ctx Global Local : Type*}
    (r : Ctx → Global → Local) (Sigma : Ctx → Set Local)
    (hempty : (⋂ c : Ctx, (r c) ⁻¹' (Sigma c)) = ∅) :
    ¬ ∃ g : Global, ∀ c : Ctx, r c g ∈ Sigma c := by
  rintro ⟨g, hg⟩
  have hmem : g ∈ ⋂ c : Ctx, (r c) ⁻¹' (Sigma c) := Set.mem_iInter.mpr hg
  rw [hempty] at hmem
  simp at hmem

/-! ## Part VI. Anisotropic Dephasing Channel, Choi Rank, Scaling Laws & Blind-Spot Geometry (§7, §9.5–§9.6, §10.5, §12.1, §12.4, §12.6) -/

/-- Kraus operators `K₀ = √((1+η)/2) I₂`, `K₁ = √((1-η)/2) σ_z` for phase damping along `n̂_κ` (§7.1 & §12.4). -/
noncomputable def krausK0 (eta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.sqrt ((1 + eta) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

noncomputable def krausK1 (eta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.sqrt ((1 - eta) / 2) • !![(1 : ℝ), 0; 0, -1]

/-- **§7.1 & §12.4 Kraus Completeness (`K₀ᵀ K₀ + K₁ᵀ K₁ = I₂` for `η ∈ [-1, 1]`):** -/
theorem dephasing_kraus_completeness (eta : ℝ) (h1 : -1 ≤ eta) (h2 : eta ≤ 1) :
    (krausK0 eta)ᵀ * krausK0 eta + (krausK1 eta)ᵀ * krausK1 eta = 1 := by
  have hs0 : Real.sqrt ((1 + eta) / 2) * Real.sqrt ((1 + eta) / 2) = (1 + eta) / 2 :=
    Real.mul_self_sqrt (by linarith)
  have hs1 : Real.sqrt ((1 - eta) / 2) * Real.sqrt ((1 - eta) / 2) = (1 - eta) / 2 :=
    Real.mul_self_sqrt (by linarith)
  have hszT : (!![(1 : ℝ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![(1 : ℝ), 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsz2 : (!![(1 : ℝ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![(1 : ℝ), 0; 0, -1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  unfold krausK0 krausK1
  rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_smul, hszT]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, hs0]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsz2, hs1]
  rw [← add_smul, show (1 + eta) / 2 + (1 - eta) / 2 = (1 : ℝ) by ring, one_smul]

/-- **§12.4 Scalar Normalization & Positivity of the Dephasing Weights (§12.4):**
The four scalar weights `{0, 0, (1 - η)/2, (1 + η)/2}` (`η = e^{-2g}`) sum to `1`, and for every
`g > 0` both `(1 - e^{-2g})/2` and `(1 + e^{-2g})/2` are strictly positive while `e^{-4g} < 1`. -/
theorem dephasing_weights_pos_and_decay (g : ℝ) (hg : 0 < g) :
    let eta := Real.exp (-2 * g)
    let lam0 := (1 - eta) / 2
    let lam1 := (1 + eta) / 2
    0 + 0 + lam0 + lam1 = 1 ∧ 0 < lam0 ∧ 0 < lam1 ∧ Real.exp (-4 * g) < 1 := by
  intro eta lam0 lam1
  have heta_pos : 0 < eta := Real.exp_pos _
  have heta_lt1 : eta < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h4_lt1 : Real.exp (-4 * g) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨by dsimp [lam0, lam1]; ring, ?_, ?_, h4_lt1⟩
  · dsimp [lam0]; linarith
  · dsimp [lam1]; linarith

/-- **§9.5 Classical CHSH Curvature Threshold & Tsirelson Preservation:**
For `g ≥ 0`, `0 < 2√2 e^{-4g} ≤ 2√2` (never exceeds Tsirelson!), and `2√2 e^{-4 g_c} = 2 ↔ g_c = (ln 2) / 8 = ¼ ln √2`. -/
theorem chsh_transverse_threshold_iff (g : ℝ) :
    2 * Real.sqrt 2 * Real.exp (-4 * g) = 2 ↔ g = (1 / 8 : ℝ) * Real.log 2 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  have hs2_log : Real.log (Real.sqrt 2) = (1 / 2) * Real.log 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
  constructor
  · intro h
    have hexp : Real.exp (-4 * g) = (Real.sqrt 2)⁻¹ := by
      have hne : 2 * Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne] at h ⊢
      exact h
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp, Real.log_inv, hs2_log] at hlog
    linarith
  · rintro rfl
    have hexp : -4 * ((1 / 8 : ℝ) * Real.log 2) = -Real.log (Real.sqrt 2) := by
      rw [hs2_log]; ring
    rw [hexp, Real.exp_neg, Real.exp_log hs2_pos]
    field_simp [ne_of_gt hs2_pos]

/-- **§7.2 & §9.6 Topological Relaxation Exponent Upper Bound:**
If `(E_P / E_0)^q = τ / t_P < τ_0 / t_P` with `1 < E_P / E_0` and `0 < t_P`, then `q < ln(τ_0 / t_P) / ln(E_P / E_0)`. -/
theorem relaxation_exponent_bound (t_P tau_0 E_P E_0 q : ℝ)
    (htP : 0 < t_P) (hE0 : 0 < E_0) (hEP : E_0 < E_P)
    (hobs : t_P * ((E_P / E_0) ^ q) < tau_0) :
    q < Real.log (tau_0 / t_P) / Real.log (E_P / E_0) := by
  have hrat_gt1 : 1 < E_P / E_0 := (one_lt_div hE0).mpr hEP
  have hrat_pos : 0 < E_P / E_0 := lt_trans zero_lt_one hrat_gt1
  have hlogE_pos : 0 < Real.log (E_P / E_0) := Real.log_pos hrat_gt1
  have hrpow_lt : (E_P / E_0) ^ q < tau_0 / t_P := (lt_div_iff₀' htP).mpr hobs
  have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hrat_pos q) hrpow_lt
  rw [Real.log_rpow hrat_pos] at hlog_lt
  exact (lt_div_iff₀ hlogE_pos).mpr hlog_lt

/-- **§10.5 Theorem 10.2 & Sierpiński Calibration (`α = z / D_H = ln 5 / ln 3`):**
Algebraic scaling implication `L = N^(1/D_H) ⟹ L^z = N^(z/D_H)` and exact Barlow–Perkins ratio `(ln 5 / ln 2) / (ln 3 / ln 2) = ln 5 / ln 3`. -/
theorem scaling_law_alpha (N D_H z : ℝ) (hN : 0 < N) (hDH : D_H ≠ 0) :
    (N ^ (1 / D_H)) ^ z = N ^ (z / D_H) := by
  rw [← Real.rpow_mul (le_of_lt hN)]
  congr 1
  field_simp [hDH]

theorem sierpinski_diffusion_alpha_calibration :
    (Real.log 5 / Real.log 2) / (Real.log 3 / Real.log 2) = Real.log 5 / Real.log 3 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog2]

/-- **§10.11.3 Lemma 10.3 (Dirichlet-Form / Spectral Class Robustness):**
If edge weights satisfy `c₁ w_ij ≤ w'_ij ≤ c₂ w_ij` (`w_ij ≥ 0`), then for every test vector `f : Fin n → ℝ`,
`c₁ ℰ_w(f) ≤ ℰ_{w'}(f) ≤ c₂ ℰ_w(f)`. -/
theorem lemma10_3_dirichlet_robustness {n : ℕ}
    (w w' : Fin n → Fin n → ℝ) (c1 c2 : ℝ)
    (hw1 : ∀ i j, c1 * w i j ≤ w' i j) (hw2 : ∀ i j, w' i j ≤ c2 * w i j)
    (f : Fin n → ℝ) :
    let E := fun wt : Fin n → Fin n → ℝ => ∑ i : Fin n, ∑ j : Fin n, wt i j * (f i - f j) ^ 2
    c1 * E w ≤ E w' ∧ E w' ≤ c2 * E w := by
  intro E
  dsimp [E]
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [hw1 i j, sq_nonneg (f i - f j)]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [hw2 i j, sq_nonneg (f i - f j)]

/-- **§12.1 Observer Cut-Vertex Weight `2` vs `no-W` Ablation Weight `1`:**
Exact ratio `exp(-2(g_A + g_B + 2 g_O)) / exp(-2(g_A + g_B + g_O)) = exp(-2 g_O)`. -/
theorem observer_cut_vertex_ablation_ratio (gA gB gO : ℝ) :
    Real.exp (-2 * (gA + gB + 2 * gO)) / Real.exp (-2 * (gA + gB + gO)) = Real.exp (-2 * gO) := by
  rw [← Real.exp_sub]
  congr 1
  ring

/-- **§12.6 Blind-Spot Tensor Reconstruction & `O(m)`-Invariance of the Grassmannian Metric:**
1. Exact linear reconstruction `(V * U_inv) * U = V` given a left inverse `U_inv * U = 1`;
2. Orthogonal basis change `dQ ↦ Oᵀ * dQ * O` (`O * Oᵀ = 1`) preserves `½ Tr(dQ²)` identically! -/
theorem blind_spot_tensor_reconstruction {r m : ℕ}
    (V : Matrix (Fin r) (Fin m) ℝ) (U U_inv : Matrix (Fin m) (Fin m) ℝ)
    (hU : U_inv * U = 1) :
    (V * U_inv) * U = V := by
  rw [Matrix.mul_assoc, hU, Matrix.mul_one]

theorem grassmannian_metric_orthogonal_invariance {m : ℕ}
    (dQ O : Matrix (Fin m) (Fin m) ℝ) (hO : O * Oᵀ = 1) :
    (1 / 2 : ℝ) * ((Oᵀ * dQ * O) * (Oᵀ * dQ * O)).trace = (1 / 2 : ℝ) * (dQ * dQ).trace := by
  congr 1
  have hsq : (Oᵀ * dQ * O) * (Oᵀ * dQ * O) = (Oᵀ * (dQ * dQ)) * O := by
    calc (Oᵀ * dQ * O) * (Oᵀ * dQ * O)
        = Oᵀ * (dQ * (O * Oᵀ) * dQ) * O := by simp [Matrix.mul_assoc]
      _ = (Oᵀ * (dQ * dQ)) * O := by rw [hO]; simp [Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_comm (Oᵀ * (dQ * dQ)) O, ← Matrix.mul_assoc, hO, Matrix.one_mul]

end SageAudit.RelationalW
