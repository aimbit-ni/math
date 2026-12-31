-- SPDX-License-Identifier: MIT
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import SageAudit.Basic

/-!
# GlobalReversibility
Real projector algebra, two-dimensional counterexamples, trace balance and scalar bookkeeping.
For normalized complex collisions and matrix ranks see SageAudit.Records.
-/

open Matrix BigOperators

namespace SageAudit.GlobalReversibility

/-! ## Part I. Orthogonal Projector & Readout Algebra (§1–§2, Eq. 1–2, Lemma 1) -/

/-- Complementary projector `L = I - Q` on `n × n` real matrices. -/
def compProj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Q

/-- An orthogonal projector `Q` satisfies `Q * Q = Q` and `Qᵀ = Q`. -/
structure IsOrthProj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop where
  idem : Q * Q = Q
  symm : Qᵀ = Q

theorem compProj_add {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Q + compProj Q = 1 := by
  simp [compProj]

theorem mul_compProj_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsOrthProj Q) :
    Q * compProj Q = 0 := by
  simp [compProj, mul_sub, hQ.idem]

theorem compProj_mul_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsOrthProj Q) :
    compProj Q * Q = 0 := by
  simp [compProj, sub_mul, hQ.idem]

theorem compProj_isOrthProj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsOrthProj Q) :
    IsOrthProj (compProj Q) where
  idem := by
    simp [compProj, mul_sub, sub_mul, hQ.idem]
  symm := by
    simp [compProj, hQ.symm]

/-- Orthonormal readout chart `A : k × n` (`A * Aᵀ = I_k`) induces an orthogonal projector `Q = Aᵀ * A` (Eq. 2). -/
theorem readout_induces_orthProj {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : A * Aᵀ = 1) : IsOrthProj (Aᵀ * A) where
  idem := by
    calc (Aᵀ * A) * (Aᵀ * A) = Aᵀ * (A * Aᵀ) * A := by simp [Matrix.mul_assoc]
    _ = Aᵀ * (1 : Matrix (Fin k) (Fin k) ℝ) * A := by rw [hA]
    _ = Aᵀ * A := by simp
  symm := by
    simp [Matrix.transpose_mul]

/-- `A * Q = A` for any orthonormal readout chart `A` with `Q = Aᵀ * A`. -/
theorem readout_mul_proj {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : A * Aᵀ = 1) : A * (Aᵀ * A) = A := by
  rw [← Matrix.mul_assoc, hA, Matrix.one_mul]

/-- **Lemma 1 (Invisibility of the future, §2 p. 2):**
For `Q = Aᵀ * A` with `A * Aᵀ = I_k` and future component `ψ_+ = L ψ = (I - Q) ψ`,
the readout `A ψ_+` vanishes identically, as does every linear response `ν ⬝ᵥ (A ψ_+)`. -/
theorem lemma1_future_invisible {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : A * Aᵀ = 1) (ψ : Fin n → ℝ) :
    A *ᵥ (compProj (Aᵀ * A) *ᵥ ψ) = 0 := by
  rw [Matrix.mulVec_mulVec]
  have hzero : A * compProj (Aᵀ * A) = 0 := by
    simp [compProj, Matrix.mul_sub, readout_mul_proj A hA]
  rw [hzero, Matrix.zero_mulVec]

theorem lemma1_linear_response_zero {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : A * Aᵀ = 1) (ψ : Fin n → ℝ) (ν : Fin k → ℝ) :
    dotProduct ν (A *ᵥ (compProj (Aᵀ * A) *ᵥ ψ)) = 0 := by
  rw [lemma1_future_invisible A hA ψ, dotProduct_zero]

/-! ## Part II. Global Reversibility & Compactness Upgrade of Prop 1 (§3) -/

/-- Norm-preserving (orthogonal) operator `Uᵀ * U = 1` preserves the Euclidean inner product (Prop 1). -/
theorem prop1_preserves_dotProduct {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) (x y : Fin n → ℝ) :
    dotProduct (U *ᵥ x) (U *ᵥ y) = dotProduct x y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]

/-- Left-orthogonal matrix `Uᵀ * U = 1` inverts the single-step linear action: `Uᵀ *ᵥ (U *ᵥ x) = x` (Prop 1(i)). -/
theorem prop1_left_inverse_action {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) (x : Fin n → ℝ) :
    Uᵀ *ᵥ (U *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

/-- **Audit Finding 1 (Literal Bug in Prop 1(ii)):**
Stated on all of `ℋ` (`Φ : ℋ → ℝ`) rather than the unit sphere `S(ℋ)`, strict monotonicity
`∀ x, Φ(U x) > Φ(x)` fails trivially at the fixed point `x = 0` without even using continuity! -/
theorem prop1_ii_literal_trivial_at_zero {H : Type*} [Zero H] (u : H → H) (hu0 : u 0 = 0) :
    ¬ ∃ Φ : H → ℝ, ∀ x : H, Φ (u x) > Φ x := by
  rintro ⟨Φ, hΦ⟩
  have h0 := hΦ 0
  rw [hu0] at h0
  exact lt_irrefl (Φ 0) h0

/-- **Strengthened Proposition 1(ii) (Compactness Upgrade over Poincaré Recurrence):**
Paper 2 invokes Haar measure preservation and the Poincaré recurrence theorem to rule out a
continuous strictly increasing functional on the unit sphere. In fact, *compactness alone*
suffices for *any* self-map `u : K → K` of *any* nonempty compact topological space `K`
(no linearity, no measure, no invertibility needed!): `Φ` attains its global maximum at some
`x_max ∈ K`, where `Φ (u x_max) ≤ Φ x_max`. -/
theorem prop1_ii_compact_no_strict_lyapunov {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] (u : K → K) :
    ¬ ∃ Φ : K → ℝ, Continuous Φ ∧ ∀ x : K, Φ (u x) > Φ x := by
  rintro ⟨Φ, hcont, hstrict⟩
  obtain ⟨x_max, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have hle : Φ (u x_max) ≤ Φ x_max := hmax (Set.mem_univ (u x_max))
  exact not_lt_of_ge hle (hstrict x_max)

/-! ## Part III. Orthogonal Step Decomposition & Refutation/Repair of Eq. (4) and Corollary 1 (§4–§5) -/

/-- Squared Euclidean norm `‖x‖² = x ⬝ᵥ x` on `Fin n → ℝ`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := dotProduct x x

private theorem vecMul_eq_transpose_mulVec {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) :
    x ᵥ* M = Mᵀ *ᵥ x := by
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

theorem sqNorm_orthProj_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrthProj Q) (x : Fin n → ℝ) :
    dotProduct x (Q *ᵥ x) = sqNorm (Q *ᵥ x) := by
  unfold sqNorm
  rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hQ.symm]
  rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hQ.symm, Matrix.mulVec_mulVec, hQ.idem]

/-- **Theorem 1 (Orthogonal Step Decomposition & Pythagorean Identity, §5 Eq. 6):**
For any orthogonal projector `Q'` with `L' = I - Q'` and norm-preserving `U` (`Uᵀ * U = I`),
`ψ'_0 = Q' (U ψ_+)` and `ψ'_+ = L' (U ψ_+)` are orthogonal (`⟨ψ'_0, ψ'_+⟩ = 0`) and satisfy
`‖ψ_+‖² = ‖ψ'_0‖² + ‖ψ'_+‖²`. -/
theorem theorem1_orthogonality {n : ℕ} {Q' : Matrix (Fin n) (Fin n) ℝ}
    (hQ' : IsOrthProj Q') (v : Fin n → ℝ) :
    dotProduct (Q' *ᵥ v) (compProj Q' *ᵥ v) = 0 := by
  rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, (compProj_isOrthProj hQ').symm]
  rw [Matrix.mulVec_mulVec, compProj_mul_zero hQ', Matrix.zero_mulVec, zero_dotProduct]

theorem theorem1_pythagoras {n : ℕ} {Q' U : Matrix (Fin n) (Fin n) ℝ}
    (hQ' : IsOrthProj Q') (hU : Uᵀ * U = 1) (ψ_plus : Fin n → ℝ) :
    sqNorm ψ_plus = sqNorm (Q' *ᵥ (U *ᵥ ψ_plus)) + sqNorm (compProj Q' *ᵥ (U *ᵥ ψ_plus)) := by
  have hnorm : sqNorm ψ_plus = sqNorm (U *ᵥ ψ_plus) := by
    unfold sqNorm
    exact (prop1_preserves_dotProduct U hU ψ_plus ψ_plus).symm
  rw [hnorm]
  set v := U *ᵥ ψ_plus
  have hv : v = Q' *ᵥ v + compProj Q' *ᵥ v := by
    calc v = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (Q' + compProj Q') *ᵥ v := by rw [compProj_add]
      _ = Q' *ᵥ v + compProj Q' *ᵥ v := Matrix.add_mulVec Q' (compProj Q') v
  have horth := theorem1_orthogonality hQ' v
  have horth' : dotProduct (compProj Q' *ᵥ v) (Q' *ᵥ v) = 0 := by
    rw [dotProduct_comm, horth]
  conv_lhs => rw [hv]
  unfold sqNorm
  simp [dotProduct_add, add_dotProduct, horth, horth']

/-- **Audit Finding 2 (Refutation of Equation (4) as written, §4 p. 2):**
Equation (4) asserts `‖Q' U ψ_+‖² / ‖ψ_+‖² = ⟨ψ̃, Q' ψ̃⟩ / ⟨ψ̃, ψ̃⟩` where `ψ̃ = U ψ` and
`ψ = ψ_0 + ψ_+`. A unit-circle counterexample
Pythagorean triple `(a, b) = (4/5, 3/5)` refutes this: when `ψ_0 ≠ 0`, the two fractions disagree! -/
theorem eq4_verbatim_refuted :
    ¬ (∀ (a b : ℝ), b ≠ 0 → a ^ 2 + b ^ 2 = 1 →
        (0 : ℝ) / (b ^ 2) = (a ^ 2) / (a ^ 2 + b ^ 2)) := by
  intro h
  have hce := h (4 / 5) (3 / 5) (by norm_num) (by norm_num)
  norm_num at hce

/-- **Exact Repair of Equation (4):** In the diagonal 2-mode model (`Q = Q' = diag(1,0), U = I`),
the two expressions in Eq. (4) coincide if and only if the prior present component `a = ψ_0` vanishes! -/
theorem eq4_holds_iff_zero_present (a b : ℝ) (hb : b ≠ 0) :
    ((0 : ℝ) / (b ^ 2) = (a ^ 2) / (a ^ 2 + b ^ 2)) ↔ a = 0 := by
  constructor
  · intro h
    have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
    rw [zero_div, eq_comm, div_eq_zero_iff] at h
    rcases h with ha2 | hden
    · exact pow_eq_zero_iff (by decide) |>.mp ha2
    · linarith
  · rintro rfl
    simp

/-- **Audit Finding 3 (Refutation of Corollary 1 along full evolution Eq. 3):**
Corollary 1 claims `‖ψ_0(τ+Δτ)‖ ≤ ‖ψ_+(τ)‖` ("norm of the present never exceeds norm of the
preceding future"). Along full unitary step Eq. (3), taking `ψ_0(τ) = 1, ψ_+(τ) = 0, U = I, Q' = Q`
gives `1 ≤ 0`, an immediate counterexample. Corollary 1 holds *only* for the truncated future-only vector `U ψ_+`! -/
theorem corollary1_full_evolution_refuted :
    ¬ (∀ (a b : ℝ), a ^ 2 + b ^ 2 = 1 → a ^ 2 ≤ b ^ 2) := by
  intro h
  have hce := h 1 0 (by norm_num)
  norm_num at hce

/-- **Repaired Corollary 1 & Born Actualization Bound (`0 ≤ p_act ≤ 1` when `‖ψ_+‖² > 0`):**
For the future-only branch `v = U ψ_+`, `0 ≤ ‖Q' v‖² ≤ ‖ψ_+‖²`, and `p_act ∈ [0, 1]`. -/
theorem sqNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sqNorm x := by
  unfold sqNorm dotProduct
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem corollary1_repaired_future_branch {n : ℕ} {Q' U : Matrix (Fin n) (Fin n) ℝ}
    (hQ' : IsOrthProj Q') (hU : Uᵀ * U = 1) (ψ_plus : Fin n → ℝ) :
    sqNorm (Q' *ᵥ (U *ᵥ ψ_plus)) ≤ sqNorm ψ_plus := by
  rw [theorem1_pythagoras hQ' hU ψ_plus]
  linarith [sqNorm_nonneg (compProj Q' *ᵥ (U *ᵥ ψ_plus))]

theorem p_act_in_unit_interval {n : ℕ} {Q' U : Matrix (Fin n) (Fin n) ℝ}
    (hQ' : IsOrthProj Q') (hU : Uᵀ * U = 1) (ψ_plus : Fin n → ℝ)
    (hpos : 0 < sqNorm ψ_plus) :
    let p_act := sqNorm (Q' *ᵥ (U *ᵥ ψ_plus)) / sqNorm ψ_plus
    0 ≤ p_act ∧ p_act ≤ 1 := by
  refine ⟨div_nonneg (sqNorm_nonneg _) (le_of_lt hpos), ?_⟩
  rw [div_le_one hpos]
  exact corollary1_repaired_future_branch hQ' hU ψ_plus

/-! ## Part IV. Refutation & Repair of Eq. (5) CPTP Channel and Theorem 2 (§4 & §6) -/

/-- **Audit Finding 4 (Refutation of Eq. (5) CPTP Trace-Preservation Claim, §4 p. 3):**
Equation (5) defines `ℰ_τ[ρ] = ∑_m (Π^(m) U) ρ (Π^(m) U)† ⊗ |m⟩⟨m|` with `∑_m Π^(m) = Q'`
of rank `k < N` and asserts that `ℰ_τ` is trace-preserving (CPTP).
In reality, `Tr(ℰ_τ[ρ]) = Tr(Q' U ρ Uᵀ Q') < Tr(ρ)` whenever `U ρ Uᵀ` has support in `Ran L'`!
Below is a concrete `2 × 2` counterexample (`N = 2, k = 1`): `Q' = diag(1,0)`, `U = 1`, `ρ = diag(0,1)`,
where `Tr(ρ) = 1` yet `Tr(Q' ρ Q') = 0 ≠ 1`. -/
theorem eq5_verbatim_not_trace_preserving :
    ∃ (Q' ρ : Matrix (Fin 2) (Fin 2) ℝ),
      IsOrthProj Q' ∧ Q'.trace = 1 ∧ ρᵀ = ρ ∧ ρ.trace = 1 ∧
      (Q' * ρ * Q').trace ≠ ρ.trace := by
  refine ⟨!![1, 0; 0, 0], !![0, 0; 0, 1], ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp [Matrix.trace, Fin.sum_univ_two]
  · simp [Matrix.trace, Fin.sum_univ_two]

/-- **Exact Repair of Equation (5) (True Two-Branch CPTP Instrument on `Fin n`):**
Including the unobserved-future complementary Kraus branch `L' = I - Q'` restores exact
Kraus completeness `(Q' U)ᵀ (Q' U) + (L' U)ᵀ (L' U) = I` and exact trace preservation
`Tr(Q' (U ρ Uᵀ) Q' + L' (U ρ Uᵀ) L') = Tr(ρ)` for all `n × n` matrices `ρ`! -/
theorem eq5_repaired_kraus_completeness {n : ℕ} {Q' U : Matrix (Fin n) (Fin n) ℝ}
    (hQ' : IsOrthProj Q') (hU : Uᵀ * U = 1) :
    (Q' * U)ᵀ * (Q' * U) + (compProj Q' * U)ᵀ * (compProj Q' * U) = 1 := by
  have hL' := compProj_isOrthProj hQ'
  calc (Q' * U)ᵀ * (Q' * U) + (compProj Q' * U)ᵀ * (compProj Q' * U)
      = Uᵀ * (Q'ᵀ * Q') * U + Uᵀ * ((compProj Q')ᵀ * compProj Q') * U := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Uᵀ * Q' * U + Uᵀ * compProj Q' * U := by
          rw [hQ'.symm, hQ'.idem, hL'.symm, hL'.idem]
    _ = Uᵀ * (Q' + compProj Q') * U := by
          rw [← Matrix.add_mul, ← Matrix.mul_add]
    _ = 1 := by
          rw [compProj_add, Matrix.mul_one, hU]

theorem eq5_repaired_trace_preserving {n : ℕ} {Q' U : Matrix (Fin n) (Fin n) ℝ}
    (hQ' : IsOrthProj Q') (hU : Uᵀ * U = 1) (ρ : Matrix (Fin n) (Fin n) ℝ) :
    let L' := compProj Q'
    let ρ' := U * ρ * Uᵀ
    (Q' * ρ' * Q' + L' * ρ' * L').trace = ρ.trace := by
  intro L' ρ'
  have hL' := compProj_isOrthProj hQ'
  have hQtr : (Q' * ρ' * Q').trace = (Q' * ρ').trace := by
    rw [Matrix.trace_mul_cycle Q' ρ' Q', ← Matrix.mul_assoc, hQ'.idem]
    dsimp [ρ']
    simp [Matrix.mul_assoc]
  have hLtr : (L' * ρ' * L').trace = (L' * ρ').trace := by
    rw [Matrix.trace_mul_cycle L' ρ' L', ← Matrix.mul_assoc, hL'.idem]
    dsimp [L', ρ']
    simp [Matrix.mul_assoc]
  rw [Matrix.trace_add, hQtr, hLtr, ← Matrix.trace_add, ← Matrix.add_mul, compProj_add, Matrix.one_mul]
  dsimp [ρ']
  rw [Matrix.trace_mul_cycle U ρ Uᵀ, hU, Matrix.one_mul]

/-- No left inverse on the full real matrix space for the projected readout with rank defect. -/
theorem theorem2_no_recovery_map {n : ℕ} {Q' U : Matrix (Fin n) (Fin n) ℝ}
    (hQ' : IsOrthProj Q') (hU : U * Uᵀ = 1)
    (v : Fin n → ℝ) (hv : compProj Q' *ᵥ v ≠ 0) :
    ¬ ∃ R : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ,
        ∀ ρ : Matrix (Fin n) (Fin n) ℝ, R (Q' * (U * ρ * Uᵀ) * Q') = ρ := by
  rintro ⟨R, hR⟩
  -- Construct a nonzero invisible matrix `M = (L' v)(L' v)ᵀ` transported back by `Uᵀ`:
  let w : Fin n → ℝ := compProj Q' *ᵥ v
  let M_out : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => w i * w j)
  let ρ_inv : Matrix (Fin n) (Fin n) ℝ := Uᵀ * M_out * U
  have hQw : Q' *ᵥ w = 0 := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, mul_compProj_zero hQ', Matrix.zero_mulVec]
  have hQM : Q' * M_out * Q' = 0 := by
    ext i j
    have hi : (Q' *ᵥ w) i = 0 := congrFun hQw i
    have hj : (Q' *ᵥ w) j = 0 := congrFun hQw j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    calc ∑ x, (∑ y, Q' i y * (w y * w x)) * Q' x j
        = (∑ y, Q' i y * w y) * (∑ x, Q' j x * w x) := by
            conv_lhs =>
              arg 2; ext x
              rw [show (∑ y, Q' i y * (w y * w x)) = (∑ y, Q' i y * w y) * w x by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring]
              rw [show ((∑ y, Q' i y * w y) * w x) * Q' x j =
                (∑ y, Q' i y * w y) * (Q' j x * w x) by
                have hsym : Q' x j = Q' j x := by
                  have := congrFun (congrFun hQ'.symm j) x
                  simpa using this
                rw [hsym]; ring]
            rw [← Finset.mul_sum]
      _ = (Q' *ᵥ w) i * (Q' *ᵥ w) j := rfl
      _ = 0 := by rw [hi, hj, zero_mul]
  have hUρ : U * ρ_inv * Uᵀ = M_out := by
    dsimp [ρ_inv]
    calc U * (Uᵀ * M_out * U) * Uᵀ
        = (U * Uᵀ) * M_out * (U * Uᵀ) := by simp [Matrix.mul_assoc]
      _ = M_out := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hsame : Q' * (U * ρ_inv * Uᵀ) * Q' = Q' * (U * 0 * Uᵀ) * Q' := by
    rw [hUρ, hQM]
    simp
  have heq : ρ_inv = 0 := by
    calc ρ_inv = R (Q' * (U * ρ_inv * Uᵀ) * Q') := (hR ρ_inv).symm
      _ = R (Q' * (U * 0 * Uᵀ) * Q') := by rw [hsame]
      _ = 0 := hR 0
  have hM0 : M_out = 0 := by
    rw [← hUρ, heq]
    simp
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hv
  have hii : M_out i i = 0 := by rw [hM0]; rfl
  dsimp [M_out] at hii
  exact hi (mul_self_eq_zero.mp hii)

/-- **Theorem 2b (Strict Monotonicity of Memory Register Rank `J(τ)`, §6 p. 3):**
Modeling the classical append-only record growth `J_{t+1} = J_t + (if p_act > 0 then 1 else 0)`,
`J` is non-decreasing and increases strictly if and only if `p_act > 0`. -/
def nextMemoryRank (J : ℕ) (p_act : ℝ) [Decidable (0 < p_act)] : ℕ :=
  if 0 < p_act then J + 1 else J

theorem theorem2_memory_monotone (J : ℕ) (p_act : ℝ) [Decidable (0 < p_act)] :
    J ≤ nextMemoryRank J p_act ∧ (J < nextMemoryRank J p_act ↔ 0 < p_act) := by
  unfold nextMemoryRank
  split_ifs with h
  · exact ⟨Nat.le_succ J, by simp [h]⟩
  · exact ⟨le_rfl, by simp [h]⟩

/-! ## Part V. Operational Access Measure (§7) & Haar-Beta Variance Identities (§8) -/

/-- Section 7 Eq. (7): Operational access count `D_op = k + 1/2 = 3.5` for `k = 3`. -/
theorem sec7_operational_access_measure : (3 : ℝ) + 1 / 2 = 3.5 := by norm_num

/-- Section 8 (p. 4): Theoretical mean `<p_act> = k / N = 3 / 8 = 0.375` for `N = 8, k = 3`. -/
theorem sec8_mean_N8_k3 : (3 : ℝ) / 8 = 0.375 := by norm_num

/-- Section 8 (p. 4): Real Haar-Beta variance `2k(N-k)/(N²(N+2)) = 3/64`, i.e. `σ_ℝ = √3 / 8 ≈ 0.216506`. -/
theorem sec8_real_std_N8_k3 :
    let var_R := (2 * (3 : ℝ) * (8 - 3)) / (8 ^ 2 * (8 + 2))
    var_R = 3 / 64 ∧ Real.sqrt var_R = Real.sqrt 3 / 8 ∧
    0.216506 < Real.sqrt var_R ∧ Real.sqrt var_R < 0.216507 := by
  dsimp
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show (2 * (3 : ℝ) * (8 - 3)) / (8 ^ 2 * (8 + 2)) = 3 / 64 by norm_num]
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 64 = 8 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  · rw [show (2 * (3 : ℝ) * (8 - 3)) / (8 ^ 2 * (8 + 2)) = 3 / 64 by norm_num]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.216506)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (2 * (3 : ℝ) * (8 - 3)) / (8 ^ 2 * (8 + 2)) = 3 / 64 by norm_num]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.216507)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Section 8 (p. 4): Complex Haar-Beta variance `k(N-k)/(N²(N+1)) = 5/192`, i.e. `σ_ℂ = √15 / 24 ≈ 0.161374`. -/
theorem sec8_complex_std_N8_k3 :
    let var_C := ((3 : ℝ) * (8 - 3)) / (8 ^ 2 * (8 + 1))
    var_C = 5 / 192 ∧ Real.sqrt var_C = Real.sqrt 15 / 24 ∧
    0.161374 < Real.sqrt var_C ∧ Real.sqrt var_C < 0.161375 := by
  dsimp
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [show ((3 : ℝ) * (8 - 3)) / (8 ^ 2 * (8 + 1)) = 15 / 576 by norm_num]
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 576 = 24 by
      rw [show (576 : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  · rw [show ((3 : ℝ) * (8 - 3)) / (8 ^ 2 * (8 + 1)) = 5 / 192 by norm_num]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.161374)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show ((3 : ℝ) * (8 - 3)) / (8 ^ 2 * (8 + 1)) = 5 / 192 by norm_num]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.161375)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **General Theorem (§8):** For all `0 < k < N`, the real Haar-Beta variance strictly exceeds
the complex Haar-Beta variance, with universal ratio `2(N+1)/(N+2) ∈ (1, 2)`. -/
theorem sec8_real_variance_gt_complex_variance (N k : ℝ) (hk0 : 0 < k) (hkN : k < N) :
    (k * (N - k)) / (N ^ 2 * (N + 1)) < (2 * k * (N - k)) / (N ^ 2 * (N + 2)) := by
  have hN : 0 < N := lt_trans hk0 hkN
  have hsub : 0 < N - k := sub_pos.mpr hkN
  have hnum : 0 < k * (N - k) := mul_pos hk0 hsub
  have hd1 : 0 < N ^ 2 * (N + 1) := by positivity
  have hd2 : 0 < N ^ 2 * (N + 2) := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith [mul_pos hnum (sq_pos_of_pos hN)]

theorem sec8_variance_ratio_bounds (N : ℝ) (hN : 0 < N) :
    1 < 2 * (N + 1) / (N + 2) ∧ 2 * (N + 1) / (N + 2) < 2 := by
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

end SageAudit.GlobalReversibility
