-- SPDX-License-Identifier: MIT
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import SageAudit.Basic

/-!
# MembraneGeometry
Selected scalar identities, Kerr relations and static fold analysis.
The finite-time theorem with its full dynamical hypotheses is in SageAudit.Collapse.
-/

namespace SageAudit.MembraneGeometry

/-! ## Part I. Area-First Schwarzschild Horizon Criterion & Effective Elasticity (§5–§7, §18) -/

/-- Effective areal radius `R_A(A) = √(A / (4π))` (§5). For `pi_val = 0` Mathlib sets the quotient to `0`. -/
noncomputable def arealRadius (A pi_val : ℝ) : ℝ :=
  Real.sqrt (A / (4 * pi_val))

/-- Critical horizon mass `M_crit(A) = (c² / (2G)) √(A / (4π))` (§6). For `G = 0` Mathlib sets the quotient to `0`. -/
noncomputable def schwarzschildAreaCritMass (G c A pi_val : ℝ) : ℝ :=
  (c ^ 2 / (2 * G)) * arealRadius A pi_val

/-- **Section 6 Area Horizon Criterion:** `R_A ≤ 2 G M / c² ↔ M_crit(A) ≤ M`. -/
theorem area_schwarzschild_iff (G c M A pi_val : ℝ)
    (hG : 0 < G) (hc : 0 < c) :
    arealRadius A pi_val ≤ 2 * G * M / (c ^ 2) ↔
      schwarzschildAreaCritMass G c A pi_val ≤ M := by
  unfold schwarzschildAreaCritMass
  have h2G : 0 < 2 * G := by positivity
  have hc2 : 0 < c ^ 2 := by positivity
  constructor
  · intro h
    rw [div_mul_eq_mul_div, div_le_iff₀ h2G]
    have h' : arealRadius A pi_val * c ^ 2 ≤ 2 * G * M := (le_div_iff₀ hc2).mp h
    linarith
  · intro h
    rw [le_div_iff₀ hc2]
    have h' : c ^ 2 * arealRadius A pi_val ≤ M * (2 * G) := by
      have h1 := h
      rw [div_mul_eq_mul_div, div_le_iff₀ h2G] at h1
      linarith
    linarith

/-- Surface-load horizon criterion `M / A ≥ c² / (8π G R_A)` (§6 p. 5). -/
theorem surface_load_horizon_iff (G c M A pi_val : ℝ)
    (hG : 0 < G) (hc : 0 < c) (hA : 0 < A) (hpi : 0 < pi_val) :
    let R_A := arealRadius A pi_val
    R_A ≤ 2 * G * M / (c ^ 2) ↔ c ^ 2 / (8 * pi_val * G * R_A) ≤ M / A := by
  intro R_A
  have hRA_pos : 0 < R_A := by
    dsimp [R_A, arealRadius]
    exact Real.sqrt_pos_of_pos (by positivity)
  have hRA_sq : R_A ^ 2 = A / (4 * pi_val) := by
    dsimp [R_A, arealRadius]
    exact Real.sq_sqrt (by positivity)
  have hA_eq : A = 4 * pi_val * R_A ^ 2 := by
    have h4pi : 4 * pi_val ≠ 0 := by positivity
    field_simp [h4pi] at hRA_sq ⊢
    linarith
  have hc2 : 0 < c ^ 2 := by positivity
  have h8 : 0 < 8 * pi_val * G * R_A := by positivity
  rw [le_div_iff₀ hc2, div_le_div_iff₀ h8 hA, hA_eq]
  have hfac : 0 < 4 * pi_val * R_A := by positivity
  constructor <;> intro h
  · have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hfac)
    linarith
  · apply le_of_mul_le_mul_right _ hfac
    linarith

/-- **Audit Tautology 1 (§7 p. 5):** The author reports verifying numerically on Sgr A* and M87*
that the two definitions of `E_XYZT` agree to `< 3 × 10⁻¹⁶` at `τ = R_A / c`.
In fact, this is a universal algebraic identity for *all* nonzero reals (`M` cancels identically). -/
theorem E_XYZT_causal_limit_identity (G c M R_A pi_val : ℝ)
    (hG : G ≠ 0) (hc : c ≠ 0) (hM : M ≠ 0) (hR : R_A ≠ 0) (hpi : pi_val ≠ 0) :
    let A := 4 * pi_val * R_A ^ 2
    let tau := R_A / c
    let p_eff := (M * c ^ 2) / (A * (c * tau))
    let eps_g := (2 * G * M) / (c ^ 2 * R_A)
    p_eff / eps_g = (c ^ 4) / (8 * pi_val * G * R_A ^ 2) := by
  intro A tau p_eff eps_g
  dsimp [p_eff, eps_g, A, tau]
  field_simp
  ring

/-- **Audit Tautology 2 (§18 p. 16):** The "reverse check" `M_back = E_XYZT ε_g A c τ / c²`
that recovered `M` to `1.38 × 10⁻¹⁶` for Sgr A* and `0` for M87* is identically `M` by definition. -/
theorem M_back_exact_tautology (G c M R_A tau pi_val : ℝ)
    (hG : G ≠ 0) (hc : c ≠ 0) (hM : M ≠ 0) (hR : R_A ≠ 0) (htau : tau ≠ 0) (hpi : pi_val ≠ 0) :
    let A := 4 * pi_val * R_A ^ 2
    let p_eff := (M * c ^ 2) / (A * (c * tau))
    let eps_g := (2 * G * M) / (c ^ 2 * R_A)
    let E_XYZT := p_eff / eps_g
    (E_XYZT * eps_g * A * c * tau) / (c ^ 2) = M := by
  intro A p_eff eps_g E_XYZT
  dsimp [E_XYZT, p_eff, eps_g, A]
  field_simp

/-! ## Part II. Kerr Spin Sector & Breakthrough 1: Universal Unruh/Hawking Crossover (§7.1–§7.2) -/

/-- Spin-corrected Kerr critical mass `M_crit(A, χ)` (§7.1 p. 6). For `G = 0` Mathlib sets the quotient to `0`. -/
noncomputable def kerrAreaCritMass (G c A pi_val chi : ℝ) : ℝ :=
  (c ^ 2 / G) * Real.sqrt (A / (8 * pi_val * (1 + Real.sqrt (1 - chi ^ 2))))

/-- At `χ = 0`, the Kerr area criterion reduces identically to the Schwarzschild area criterion (§7.1 p. 6–7). -/
theorem kerrAreaCritMass_zero_eq_schwarzschild (G c A pi_val : ℝ)
    (hG : G ≠ 0) (hA : 0 ≤ A) (hpi : 0 < pi_val) :
    kerrAreaCritMass G c A pi_val 0 = schwarzschildAreaCritMass G c A pi_val := by
  unfold kerrAreaCritMass schwarzschildAreaCritMass arealRadius
  have h1 : Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by simp
  rw [h1]
  have harg : A / (8 * pi_val * (1 + 1)) = (A / (4 * pi_val)) / 4 := by ring
  rw [harg, Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  field_simp

/-- At extremal Kerr `χ = 1`, the spinless formula underestimates `M_crit` by `1 - 1/√2 ≈ 29.29%` (§7.1 p. 7). -/
theorem kerr_extremal_scalar_error_29_29_percent :
    0.29289 < 1 - 1 / Real.sqrt 2 ∧ 1 - 1 / Real.sqrt 2 < 0.29290 := by
  have hlow : (1.41421 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhigh : Real.sqrt 2 < (1.41422 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · have : 1 / Real.sqrt 2 < 1 / 1.41421 :=
      one_div_lt_one_div_of_lt (by norm_num) hlow
    linarith
  · have : 1 / 1.41422 < 1 / Real.sqrt 2 :=
      one_div_lt_one_div_of_lt hspos hhigh
    linarith

/-- **Breakthrough 1a (§7.1–§7.2):** Setting `s = √(1 - χ²) ∈ [0, 1]`, the squared dimensionless
Kerr edge speed `β_∂² = χ² / (2(1 + s))` simplifies identically to `(1 - s) / 2 ≤ 1/2 < 1`,
and the squared Lorentz factor `γ_∂² = 1 / (1 - β_∂²)` simplifies identically to `2 / (1 + s) ∈ [1, 2]`. -/
theorem kerr_beta_sq_exact (chi s : ℝ) (hs : s ^ 2 = 1 - chi ^ 2) (hs_pos : -1 < s) :
    chi ^ 2 / (2 * (1 + s)) = (1 - s) / 2 := by
  have h1s : 1 + s ≠ 0 := by linarith
  have hchi : chi ^ 2 = (1 - s) * (1 + s) := by linarith
  rw [hchi]
  field_simp [h1s]

theorem kerr_beta_sq_subluminal_bound (chi s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs : s ^ 2 = 1 - chi ^ 2) :
    0 ≤ chi ^ 2 / (2 * (1 + s)) ∧ chi ^ 2 / (2 * (1 + s)) ≤ 1 / 2 := by
  rw [kerr_beta_sq_exact chi s hs (by linarith)]
  constructor <;> linarith

theorem kerr_gamma_sq_exact (chi s : ℝ) (hs0 : 0 ≤ s) (hs : s ^ 2 = 1 - chi ^ 2) :
    1 / (1 - chi ^ 2 / (2 * (1 + s))) = 2 / (1 + s) := by
  rw [kerr_beta_sq_exact chi s hs (by linarith)]
  have hsub : 1 - (1 - s) / 2 = (1 + s) / 2 := by ring
  rw [hsub, one_div_div]

/-- **Breakthrough 1b (Universal Mass-Independence of `T_U / T_H`, §7.2):**
Using the manuscript's definitions `r_g = G M / c²`, `R_A = r_g √(2(1 + s))`,
`Ω_H = χ c / (2 r_g (1 + s))`, `a_∂ = γ_∂² Ω_H² R_A`, `T_U = ℏ a_∂ / (2π c k_B)`,
and Kerr Hawking temperature `T_H = ℏ c s / (4π k_B r_g (1 + s))`,
the ratio `T_U / T_H` is **completely independent of `M, G, c, ℏ, k_B`** and equals
`√2 (1 - s) / (s √(1 + s))`! The premises make `T_H ≠ 0`, so Mathlib's convention `x / 0 = 0` is never used. -/
theorem kerr_unruh_to_hawking_mass_independent
    (hbar c kB r_g chi s pi_val : ℝ)
    (hhbar : hbar ≠ 0) (hc : 0 < c) (hkB : kB ≠ 0) (hrg : 0 < r_g) (hpi : pi_val ≠ 0)
    (hs_pos : 0 < s) (hs : s ^ 2 = 1 - chi ^ 2) :
    let R_A := r_g * Real.sqrt (2 * (1 + s))
    let Omega_H := (chi * c) / (2 * r_g * (1 + s))
    let gamma_sq := 2 / (1 + s)
    let a_edge := gamma_sq * Omega_H ^ 2 * R_A
    let T_U := (hbar * a_edge) / (2 * pi_val * c * kB)
    let T_H := (hbar * c * s) / (4 * pi_val * kB * r_g * (1 + s))
    T_U / T_H = (Real.sqrt 2 * (1 - s)) / (s * Real.sqrt (1 + s)) := by
  intro R_A Omega_H gamma_sq a_edge T_U T_H
  have h1s_pos : 0 < 1 + s := by linarith
  have hsqrt_mul : Real.sqrt (2 * (1 + s)) = Real.sqrt 2 * Real.sqrt (1 + s) :=
    Real.sqrt_mul (by norm_num) (1 + s)
  have hsqrt_sq : Real.sqrt (1 + s) * Real.sqrt (1 + s) = 1 + s :=
    Real.mul_self_sqrt (le_of_lt h1s_pos)
  have hchi : chi ^ 2 = (1 - s) * (1 + s) := by linarith
  dsimp [T_U, T_H, a_edge, gamma_sq, Omega_H, R_A]
  rw [hsqrt_mul]
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hrg_ne : r_g ≠ 0 := ne_of_gt hrg
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have h1s_ne : 1 + s ≠ 0 := ne_of_gt h1s_pos
  have hsq1s_ne : Real.sqrt (1 + s) ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos h1s_pos)
  field_simp [hhbar, hc_ne, hkB, hrg_ne, hpi, hs_ne, h1s_ne, hsq1s_ne]
  have hsq : Real.sqrt (1 + s) ^ 2 = 1 + s := Real.sq_sqrt (le_of_lt h1s_pos)
  rw [hsq, hchi]
  ring

/-- Endpoint sign checks and arithmetic bounds for the transition polynomial. -/
theorem unruh_eq_hawking_iff_cubic (s : ℝ) (hs_pos : 0 < s) (hs_le : s ≤ 1) :
    ((Real.sqrt 2 * (1 - s)) / (s * Real.sqrt (1 + s)) = 1) ↔
      s ^ 3 - s ^ 2 + 4 * s - 2 = 0 := by
  have h1s : 0 < 1 + s := by linarith
  have hden : 0 < s * Real.sqrt (1 + s) := mul_pos hs_pos (Real.sqrt_pos_of_pos h1s)
  rw [div_eq_one_iff_eq (ne_of_gt hden)]
  have hlhs_nn : 0 ≤ Real.sqrt 2 * (1 - s) :=
    mul_nonneg (Real.sqrt_nonneg 2) (by linarith)
  have hrhs_nn : 0 ≤ s * Real.sqrt (1 + s) := le_of_lt hden
  constructor
  · intro h
    have hsq : (Real.sqrt 2 * (1 - s)) ^ 2 = (s * Real.sqrt (1 + s)) ^ 2 := by rw [h]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1s_sq : (Real.sqrt (1 + s)) ^ 2 = 1 + s := Real.sq_sqrt (le_of_lt h1s)
    nlinarith
  · intro hcub
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1s_sq : (Real.sqrt (1 + s)) ^ 2 = 1 + s := Real.sq_sqrt (le_of_lt h1s)
    have hsq : (Real.sqrt 2 * (1 - s)) ^ 2 = (s * Real.sqrt (1 + s)) ^ 2 := by
      calc (Real.sqrt 2 * (1 - s)) ^ 2 = (Real.sqrt 2) ^ 2 * (1 - s) ^ 2 := by ring
        _ = 2 * (1 - s) ^ 2 := by rw [h2]
        _ = s ^ 2 * (1 + s) := by linarith
        _ = s ^ 2 * (Real.sqrt (1 + s)) ^ 2 := by rw [h1s_sq]
        _ = (s * Real.sqrt (1 + s)) ^ 2 := by ring
    nlinarith [sq_nonneg (Real.sqrt 2 * (1 - s) - s * Real.sqrt (1 + s))]

theorem unruh_hawking_cubic_strict_mono {s1 s2 : ℝ} (h12 : s1 < s2) :
    s1 ^ 3 - s1 ^ 2 + 4 * s1 - 2 < s2 ^ 3 - s2 ^ 2 + 4 * s2 - 2 := by
  -- Difference = (s2 - s1) * ((s1 + s2 / 2 - 1 / 2)^2 + (3 / 4) * (s2 - 1 / 3)^2 + 11 / 3) > 0:
  have hdiff :
      (s2 ^ 3 - s2 ^ 2 + 4 * s2 - 2) - (s1 ^ 3 - s1 ^ 2 + 4 * s1 - 2) =
      (s2 - s1) * ((s1 + s2 / 2 - 1 / 2) ^ 2 + 3 / 4 * (s2 - 1 / 3) ^ 2 + 11 / 3) := by
    ring
  have hpos1 : 0 < s2 - s1 := sub_pos.mpr h12
  have hpos2 : 0 < (s1 + s2 / 2 - 1 / 2) ^ 2 + 3 / 4 * (s2 - 1 / 3) ^ 2 + 11 / 3 := by
    positivity
  linarith [mul_pos hpos1 hpos2]

theorem unruh_hawking_critical_spin_bracket :
    let P := fun s : ℝ => s ^ 3 - s ^ 2 + 4 * s - 2
    P 0.533 < 0 ∧ 0 < P 0.534 ∧
    (0.8454 : ℝ) ^ 2 < 1 - 0.534 ^ 2 ∧ 1 - 0.533 ^ 2 < (0.8462 : ℝ) ^ 2 := by
  dsimp
  norm_num

/-! ## Part III. Keplerian Balance, Membrane Wave Speed, EHT Duality & Planck Cutoff (§7.3–§7.4, §13, §17, §23) -/

/-- §7.3 Keplerian circularization balance: at `R_circ = ℓ² / (G M)` and `Ω_K² = G M / R³`,
centripetal acceleration `Ω_K² R_circ` balances `G M / R_circ²` identically. The premises `G, M, ℓ ≠ 0` give
`R_circ ≠ 0`, so Mathlib's convention `x / 0 = 0` is never used. -/
theorem kepler_circularization_balance (G M ell : ℝ)
    (hG : G ≠ 0) (hM : M ≠ 0) (hell : ell ≠ 0) :
    let R := ell ^ 2 / (G * M)
    let Omega_sq := G * M / (R ^ 3)
    Omega_sq * R = G * M / (R ^ 2) := by
  intro R Omega_sq
  dsimp [Omega_sq, R]
  field_simp

/-- §7.4 & §13 Membrane wave speed matches speed of light `√(T / μ) = c ↔ T = μ c²` (`μ, c > 0, T ≥ 0`). -/
theorem membrane_wave_speed_iff (T mu c : ℝ) (hT : 0 ≤ T) (hmu : 0 < mu) (hc : 0 < c) :
    Real.sqrt (T / mu) = c ↔ T = mu * c ^ 2 := by
  constructor
  · intro h
    have hsq : (Real.sqrt (T / mu)) ^ 2 = c ^ 2 := by rw [h]
    rw [Real.sq_sqrt (div_nonneg hT (le_of_lt hmu)), div_eq_iff (ne_of_gt hmu)] at hsq
    linarith
  · rintro rfl
    rw [mul_div_cancel_left₀ _ (ne_of_gt hmu), Real.sqrt_sq (le_of_lt hc)]

/-- §17 EHT shadow direct/inverse relative-error duality:
Since `D_pred(M) = 6 √3 G M / c²` is linear in `M`, `M_inv / M - 1 = D_obs / D_pred - 1`,
which immediately gives `(1 + δ_D)(1 + δ_M) = 1` when comparing `D_pred / D_obs` vs `M_inv / M`
(explaining Sgr A*'s `+2.81%` vs `-2.73%` and M87*'s `-5.50%` vs `+5.82%`!). The case `M = 0` cannot occur: by Mathlib's
convention `M_inv / 0 = 0`, while `D_obs / D_pred ≠ 0` by the premises. -/
theorem eht_direct_inverse_duality (D_pred D_obs M M_inv : ℝ)
    (hDp : D_pred ≠ 0) (hDo : D_obs ≠ 0)
    (hrel : M_inv / M = D_obs / D_pred) :
    (D_pred / D_obs) * (M_inv / M) = 1 := by
  rw [hrel]
  field_simp

/-- §23 Universe scaling law under fixed density cutoff `ρ_max`:
Scaling observable radius by `λ > 0` scales mass as `M_U = λ³ M_obs`, minimum cutoff radius as
`R_min,U = λ R_min,obs`, and maximum dimensionless membrane depth as `Ψ_max,U = λ² Ψ_max,obs`! -/
theorem planck_cutoff_lambda_sq_scaling (G c M_obs R_min_obs lam : ℝ)
    (hc : c ≠ 0) (hR : R_min_obs ≠ 0) (hlam : lam ≠ 0) :
    let M_U := lam ^ 3 * M_obs
    let R_min_U := lam * R_min_obs
    let Psi_obs := G * M_obs / (c ^ 2 * R_min_obs)
    let Psi_U := G * M_U / (c ^ 2 * R_min_U)
    Psi_U = lam ^ 2 * Psi_obs := by
  intro M_U R_min_U Psi_obs Psi_U
  dsimp [Psi_U, Psi_obs, M_U, R_min_U]
  field_simp

/-! ## Part IV. Discrete Membrane Superposition & 8-Point Ring Symmetry (§3–§4, §16, §25) -/

/-- Any linear discrete Poisson/Laplace operator `L : (Grid → ℝ) → (Grid → ℝ)` satisfies exact
superposition `L (u_center + u_ring) - L u_center - L u_ring = 0` (§25's `1.11 × 10⁻¹⁵` check). -/
theorem discrete_poisson_superposition {Grid : Type*}
    (L : (Grid → ℝ) →ₗ[ℝ] (Grid → ℝ)) (u_center u_ring : Grid → ℝ) :
    L (u_center + u_ring) - L u_center - L u_ring = 0 := by
  rw [map_add]
  abel

/-- **Section 16 & 25 Ring Symmetry Theorem:**
If a potential `u : ℝ × ℝ → ℝ` is built from `m` equal loads paired by central inversion
`(x₀ + dx_k, y₀ + dy_k)` and `(x₀ - dx_k, y₀ - dy_k)` with any radially symmetric kernel `K(r²)`,
it is even under central inversion about `(x₀, y₀)` and its central finite-difference gradient at `(x₀, y₀)` vanishes identically. -/
def symmetricPairPotential (K : ℝ → ℝ) (x0 y0 dx dy : ℝ) (x y : ℝ) : ℝ :=
  K ((x - (x0 + dx)) ^ 2 + (y - (y0 + dy)) ^ 2) +
  K ((x - (x0 - dx)) ^ 2 + (y - (y0 - dy)) ^ 2)

theorem symmetricPair_even_about_center (K : ℝ → ℝ) (x0 y0 dx dy hx hy : ℝ) :
    symmetricPairPotential K x0 y0 dx dy (x0 + hx) (y0 + hy) =
    symmetricPairPotential K x0 y0 dx dy (x0 - hx) (y0 - hy) := by
  unfold symmetricPairPotential
  have h1 : ((x0 + hx) - (x0 + dx)) ^ 2 + ((y0 + hy) - (y0 + dy)) ^ 2 =
            ((x0 - hx) - (x0 - dx)) ^ 2 + ((y0 - hy) - (y0 - dy)) ^ 2 := by ring
  have h2 : ((x0 + hx) - (x0 - dx)) ^ 2 + ((y0 + hy) - (y0 - dy)) ^ 2 =
            ((x0 - hx) - (x0 + dx)) ^ 2 + ((y0 - hy) - (y0 + dy)) ^ 2 := by ring
  rw [h1, h2, add_comm]

/-- Central finite-difference gradient `(u(x₀+h, y₀) - u(x₀-h, y₀)) / (2h)` of an 8-load ring
(4 antipodal pairs) is identically `(0, 0)` for every grid spacing `h` (§16 & §25). -/
theorem ring8_central_diff_gradient_zero
    (K : ℝ → ℝ) (x0 y0 : ℝ) (dx dy : Fin 4 → ℝ) (h : ℝ) :
    let u := fun x y => ∑ k : Fin 4, symmetricPairPotential K x0 y0 (dx k) (dy k) x y
    (u (x0 + h) y0 - u (x0 - h) y0) / (2 * h) = 0 ∧
    (u x0 (y0 + h) - u x0 (y0 - h)) / (2 * h) = 0 := by
  intro u
  have hx : u (x0 + h) y0 = u (x0 - h) y0 := by
    dsimp [u]
    refine Finset.sum_congr rfl fun k _ => ?_
    simpa using symmetricPair_even_about_center K x0 y0 (dx k) (dy k) h 0
  have hy : u x0 (y0 + h) = u x0 (y0 - h) := by
    dsimp [u]
    refine Finset.sum_congr rfl fun k _ => ?_
    simpa using symmetricPair_even_about_center K x0 y0 (dx k) (dy k) 0 h
  simp [hx, hy]

/-! ## Part V. Cosmological Finite-Membrane Dynamics & Breakthrough 2: The `4/27` Collapse Catastrophe (§19–§21) -/

/-- §19–§21 Matter volume density `∝ a⁻³` and surface load `∝ a⁻²` decay strictly as scale factor `a` grows. -/
theorem matter_surface_load_decays (M_U R0 a1 a2 pi_val : ℝ)
    (hM : 0 < M_U) (hR : 0 < R0) (hpi : 0 < pi_val) (ha1 : 0 < a1) (ha12 : a1 < a2) :
    M_U / (4 * pi_val * (a2 * R0) ^ 2) < M_U / (4 * pi_val * (a1 * R0) ^ 2) := by
  apply div_lt_div_of_pos_left hM (by positivity)
  have hsq : (a1 * R0) ^ 2 < (a2 * R0) ^ 2 := by
    apply sq_lt_sq'
    · linarith [mul_pos ha1 hR, mul_pos (lt_trans ha1 ha12) hR]
    · exact mul_lt_mul_of_pos_right ha12 hR
  exact mul_lt_mul_of_pos_left hsq (by positivity)

/-- §20 Effective 1D cosmological membrane potential `V(R) = ½ K_U (R - R_*)² - A / R`
(`A = G M_U M_eff`). Physically `R > 0`; at `R = 0` Mathlib's convention `A / 0 = 0` drops the attractive term. -/
noncomputable def cosmoPotential (K_U R_star A R : ℝ) : ℝ :=
  (1 / 2) * K_U * (R - R_star) ^ 2 - A / R

/-- §20 Total energy `ℰ_U(R, R') = ½ M_eff R'² + V(R)`. -/
noncomputable def cosmoEnergy (M_eff K_U R_star A R R_dot : ℝ) : ℝ :=
  (1 / 2) * M_eff * R_dot ^ 2 + cosmoPotential K_U R_star A R

/-- **Section 20 Upper-Radius Turning Bound:** When `K_U > 0` and `R > 0`, any state with energy `E₀`
and kinetic energy `½ M_eff R'² ≥ 0` satisfies `½ K_U (R - R_*)² ≤ E₀ + A / R`; hence for `R ≥ 1`
(avoiding the `R → 0⁺` sink!), expansion is strictly bounded above and cannot reach `R → +∞`! -/
theorem cosmo_upper_expansion_bounded (M_eff K_U R_star A R R_dot E0 : ℝ)
    (hM : 0 ≤ M_eff) (hK : 0 < K_U) (hA : 0 ≤ A) (hR1 : 1 ≤ R)
    (hE : cosmoEnergy M_eff K_U R_star A R R_dot ≤ E0) :
    (R - R_star) ^ 2 ≤ (2 / K_U) * (E0 + A) := by
  unfold cosmoEnergy cosmoPotential at hE
  have hkin : 0 ≤ (1 / 2) * M_eff * R_dot ^ 2 := by positivity
  have hAR : A / R ≤ A := div_le_self hA hR1
  have hpot : K_U * (R - R_star) ^ 2 ≤ 2 * (E0 + A) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' hK]
  linarith

/-- **Section 20 Energy Dissipation Identity (`dℰ_U / dt = -Γ_U R'² ≤ 0`):**
Along any differentiable trajectory `(R(t), v(t))` with `R'(t) = v(t)`, `R(t) ≠ 0`, and
`M_eff v'(t) = -Γ_U v(t) - K_U (R(t) - R_*) - A / R(t)²`, the time derivative of `ℰ_U` is `-Γ_U v(t)² ≤ 0`. -/
theorem cosmo_energy_dissipation_deriv
    (M_eff Gamma_U K_U R_star A : ℝ) (hGamma : 0 ≤ Gamma_U)
    (R v : ℝ → ℝ) (t : ℝ) (hRt : R t ≠ 0)
    (hdR : HasDerivAt R (v t) t)
    (hdv : ∃ a_t, HasDerivAt v a_t t ∧
      M_eff * a_t = -Gamma_U * v t - K_U * (R t - R_star) - A / (R t) ^ 2) :
    ∃ dE, HasDerivAt (fun s => cosmoEnergy M_eff K_U R_star A (R s) (v s)) dE t ∧
      dE = -Gamma_U * (v t) ^ 2 ∧ dE ≤ 0 := by
  rcases hdv with ⟨a_t, hdv_at, heom⟩
  unfold cosmoEnergy cosmoPotential
  have h1 : HasDerivAt (fun s => (1 / 2) * M_eff * (v s) ^ 2)
      ((1 / 2) * M_eff * (2 * v t * a_t)) t := by
    have hv2 : HasDerivAt (fun s => (v s) ^ 2) (2 * (v t) ^ (2 - 1) * a_t) t :=
      hdv_at.pow 2
    simpa [pow_one] using hv2.const_mul ((1 / 2) * M_eff)
  have h2 : HasDerivAt (fun s => (1 / 2) * K_U * (R s - R_star) ^ 2)
      ((1 / 2) * K_U * (2 * (R t - R_star) * v t)) t := by
    have hRsub : HasDerivAt (fun s => R s - R_star) (v t) t := hdR.sub_const R_star
    have hR2 : HasDerivAt (fun s => (R s - R_star) ^ 2) (2 * (R t - R_star) ^ (2 - 1) * v t) t :=
      hRsub.pow 2
    simpa [pow_one] using hR2.const_mul ((1 / 2) * K_U)
  have h3 : HasDerivAt (fun s => A / R s) (-A * v t / (R t) ^ 2) t := by
    have hinv : HasDerivAt (fun s => (R s)⁻¹) (-(v t) / (R t) ^ 2) t := hdR.inv hRt
    have hfn : (fun s => A / R s) = (fun s => A * (R s)⁻¹) := by
      ext s; exact div_eq_mul_inv A (R s)
    rw [hfn, show -A * v t / (R t) ^ 2 = A * (-(v t) / (R t) ^ 2) by ring]
    exact hinv.const_mul A
  have htot := (h1.add (h2.sub h3))
  have heq : (1 / 2) * M_eff * (2 * v t * a_t) +
        ((1 / 2) * K_U * (2 * (R t - R_star) * v t) - -A * v t / (R t) ^ 2) =
        -Gamma_U * (v t) ^ 2 := by
    calc (1 / 2) * M_eff * (2 * v t * a_t) +
          ((1 / 2) * K_U * (2 * (R t - R_star) * v t) - -A * v t / (R t) ^ 2)
        = v t * (M_eff * a_t) + K_U * (R t - R_star) * v t + A * v t / (R t) ^ 2 := by ring
      _ = v t * (-Gamma_U * v t - K_U * (R t - R_star) - A / (R t) ^ 2) +
          K_U * (R t - R_star) * v t + A * v t / (R t) ^ 2 := by rw [heom]
      _ = -Gamma_U * (v t) ^ 2 := by ring
  refine ⟨_, htot, heq, ?_⟩
  rw [heq]
  nlinarith [sq_nonneg (v t)]

/-- **Breakthrough 2a (Sharp `4/27` Fold Bound via SOS `sq_nonneg (3R - 2R_*)`):**
For all `R > 0` and `R_* ≥ 0`, `R² (R_* - R) ≤ (4 / 27) R_*³`. The equality case follows separately. -/
theorem cosmo_fold_cubic_bound (R R_star : ℝ) (hR : 0 < R) (hRs : 0 ≤ R_star) :
    R ^ 2 * (R_star - R) ≤ (4 / 27) * R_star ^ 3 := by
  have hid : (4 / 27) * R_star ^ 3 - R ^ 2 * (R_star - R) =
      ((3 * R + R_star) * (3 * R - 2 * R_star) ^ 2) / 27 := by ring
  have hnn : 0 ≤ ((3 * R + R_star) * (3 * R - 2 * R_star) ^ 2) / 27 := by positivity
  linarith

theorem cosmo_fold_cubic_eq_iff (R R_star : ℝ) (hR : 0 < R) (hRs : 0 ≤ R_star) :
    R ^ 2 * (R_star - R) = (4 / 27) * R_star ^ 3 ↔ R = (2 / 3) * R_star := by
  constructor
  · intro h
    have hid : ((3 * R + R_star) * (3 * R - 2 * R_star) ^ 2) / 27 = 0 := by
      calc ((3 * R + R_star) * (3 * R - 2 * R_star) ^ 2) / 27
          = (4 / 27) * R_star ^ 3 - R ^ 2 * (R_star - R) := by ring
        _ = 0 := by linarith
    have hpos : 0 < 3 * R + R_star := by linarith
    have hsq0 : (3 * R - 2 * R_star) ^ 2 = 0 := by nlinarith
    have hlin : 3 * R - 2 * R_star = 0 := pow_eq_zero_iff (by decide) |>.mp hsq0
    linarith
  · rintro rfl
    ring

/-- Static positivity of the force for nonpositive rest radius. -/
theorem cosmo_no_equilibrium_nonpos_Rstar (R R_star K_U A : ℝ)
    (hR : 0 < R) (hRs : R_star ≤ 0) (hK : 0 < K_U) (hA : 0 < A) :
    0 < K_U * (R - R_star) + A / (R ^ 2) := by
  have h1 : 0 < K_U * (R - R_star) := mul_pos hK (by linarith)
  have h2 : 0 < A / (R ^ 2) := by positivity
  linarith

theorem cosmo_no_equilibrium_above_fold (R R_star K_U A : ℝ)
    (hR : 0 < R) (hRs : 0 ≤ R_star) (hK : 0 < K_U)
    (hfold : (4 / 27) * R_star ^ 3 < A / K_U) :
    0 < K_U * (R - R_star) + A / (R ^ 2) := by
  have hbound := cosmo_fold_cubic_bound R R_star hR hRs
  have hlt : R ^ 2 * (R_star - R) < A / K_U := lt_of_le_of_lt hbound hfold
  have hKlt : K_U * (R ^ 2 * (R_star - R)) < A := (lt_div_iff₀' hK).mp hlt
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hnum : 0 < K_U * R ^ 2 * (R - R_star) + A := by nlinarith
  have hrew : K_U * (R - R_star) + A / (R ^ 2) =
      (K_U * R ^ 2 * (R - R_star) + A) / (R ^ 2) := by
    field_simp [ne_of_gt hR]
  rw [hrew]
  exact div_pos hnum hR2

/-- **Breakthrough 2c (Exact Location & Static Curvature Sign Split of Equilibria Below the Fold):**
At any equilibrium `R_eq > 0` satisfying `K_U (R_eq - R_*) + A / R_eq² = 0` (`K_U, A > 0`):
1. `R_eq < R_*` strictly (the equilibrium radius lies strictly inside the unloaded radius `R_*`);
2. The static second-derivative expression `K_U - 2 A / R_eq³` factors as `(K_U / R_eq) (3 R_eq - 2 R_*)`,
   and the third conjunct characterizes positive static curvature (`0 < K_U - 2 A / R_eq³`) by `(2/3) R_* < R_eq`. -/
theorem cosmo_equilibrium_location_and_curvature (R_eq R_star K_U A : ℝ)
    (hR : 0 < R_eq) (hK : 0 < K_U) (hA : 0 < A)
    (heq : K_U * (R_eq - R_star) + A / (R_eq ^ 2) = 0) :
    R_eq < R_star ∧
    K_U - 2 * A / (R_eq ^ 3) = (K_U / R_eq) * (3 * R_eq - 2 * R_star) ∧
    (0 < K_U - 2 * A / (R_eq ^ 3) ↔ (2 / 3) * R_star < R_eq) := by
  have hA_eq : A = K_U * R_eq ^ 2 * (R_star - R_eq) := by
    have hR2 : R_eq ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hR)
    have h1 : A / (R_eq ^ 2) = K_U * (R_star - R_eq) := by linarith
    rw [div_eq_iff hR2] at h1
    linarith
  have hlt : R_eq < R_star := by
    have hpos : 0 < K_U * R_eq ^ 2 := by positivity
    nlinarith
  have hcurv : K_U - 2 * A / (R_eq ^ 3) = (K_U / R_eq) * (3 * R_eq - 2 * R_star) := by
    rw [hA_eq]
    field_simp [ne_of_gt hR]
    ring
  refine ⟨hlt, hcurv, ?_⟩
  rw [hcurv]
  have hKR : 0 < K_U / R_eq := div_pos hK hR
  constructor
  · intro hpos
    have : 0 < 3 * R_eq - 2 * R_star := (mul_pos_iff_of_pos_left hKR).mp hpos
    linarith
  · intro hgt
    exact mul_pos hKR (by linarith)

end SageAudit.MembraneGeometry
