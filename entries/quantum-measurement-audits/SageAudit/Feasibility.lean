-- SPDX-License-Identifier: MIT
import SageAudit.Exclusion
noncomputable section
namespace SageAudit.Exclusion
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
def halfMixed := (1/2 : ℝ) • proj
lemma trace_sing : sing.trace = 1 :=
  (Matrix.trace_vecMulVec half sign).trans ((dotProduct_comm _ _).trans unit_dot)
lemma trace_qubit : (1 : Op Q).trace = 2 := by norm_num
lemma trace_proj : proj.trace = 2 :=
  (Matrix.trace_kronecker sing (1 : Op Q)).trans
    ((congrArg₂ (· * ·) trace_sing trace_qubit).trans (one_mul _))
lemma half_scale : (1/2:ℝ) • (2:ℂ) = 1 := by norm_num
lemma half_pos : (0:ℝ) ≤ 1/2 := by norm_num
lemma positive_proj : proj.PosSemidef :=
  let e := (congrArg (· * proj) proj_adj).trans proj_idem
  e ▸ Matrix.posSemidef_conjTranspose_mul_self proj
lemma trace_mixed : halfMixed.trace = 1 :=
  (Matrix.trace_smul (1/2:ℝ) proj).trans
    ((congrArg (fun z : ℂ => (1/2:ℝ) • z) trace_proj).trans half_scale)
lemma supported_mixed : proj * halfMixed = halfMixed :=
  (Matrix.mul_smul proj (1/2:ℝ) proj).trans
    (congrArg (fun z => (1/2:ℝ) • z) proj_idem)

theorem feasible_mixed :
    halfMixed.PosSemidef ∧ halfMixed.trace = 1 ∧ (proj * halfMixed).trace = 1 :=
  ⟨positive_proj.smul half_pos, trace_mixed, (congrArg Matrix.trace supported_mixed).trans trace_mixed⟩
end SageAudit.Exclusion
