-- SPDX-License-Identifier: MIT
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
noncomputable section
namespace SageAudit.Exclusion
open Matrix
open scoped ComplexOrder Kronecker MatrixOrder
abbrev Q := Fin 2
abbrev Pair := Q × Q
abbrev Op (ι : Type*) := Matrix ι ι ℂ
/-- Tensor order (0,2),1. The factor 1/2 is on the ket side of the outer product. -/
def sign : Pair → ℂ := fun p => !![0,1;-1,0] p.1 p.2
def half : Pair → ℂ := fun p => sign p / 2
def sing : Op Pair := vecMulVec half sign
def proj : Op (Pair × Q) := sing ⊗ₖ (1 : Op Q)
def observable (S M : Op Q) : Op (Pair × Q) := (S ⊗ₖ (1 : Op Q)) ⊗ₖ M

section Algebra
variable {A : Type*} [Ring A]
lemma compl (p : A) (hi : p*p=p) : (1-p)*(1-p)=1-p :=
  IsIdempotentElem.one_sub (a := p) hi
lemma kill (p x : A) (h : (1-p)*x=0) : p*x=x :=
  (sub_eq_zero.mp ((one_sub_mul p x).symm.trans h)).symm
lemma regroup (q x y : A) : q*(x*y)*q = (q*x)*(y*q) := by grind (splits := 4) (ematch := 3)
lemma left_support (p x y : A) (hx : p*x=x) : p*(x*y)=x*y := by grind (splits := 4) (ematch := 3)
lemma support_both (p a : A) (hl : p*a=a) (hr : a*p=a) : p*a*p=a := by norm_num [*]
lemma cycle_regroup (p o a : A) : p*(o*(p*a))=p*o*p*a := by grind (splits := 4) (ematch := 3)
end Algebra
section Support
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma factor (ρ : Op ι) (h : ρ.PosSemidef) : ∃ X : Op ι, ρ = X * X.conjTranspose :=
  (CStarAlgebra.nonneg_iff_eq_mul_star_self (a := ρ)).mp (Matrix.nonneg_iff_posSemidef.mpr h)
lemma diff_adj (P : Op ι) (h : P.conjTranspose = P) : (1-P).conjTranspose = 1-P := by norm_num [*]
lemma adj_prod (P X : Op ι) (h : P.conjTranspose = P) :
    (P * X).conjTranspose = X.conjTranspose * P := by norm_num [*]
lemma adj_fixed (P ρ : Op ι) (h : P.conjTranspose = P) (hρ : ρ.conjTranspose = ρ)
    (hl : P*ρ=ρ) : ρ*P=ρ :=
  ((adj_prod P ρ h).trans (congrArg (· * P) hρ)).symm.trans
    ((congrArg Matrix.conjTranspose hl).trans hρ)
lemma proj_trace (P ρ : Op ι) (hi : P*P=P) : (P*ρ*P).trace = (P*ρ).trace :=
  (Matrix.trace_mul_cycle P ρ P).trans (congrArg (fun x => (x*ρ).trace) hi)
lemma deficit (P ρ : Op ι) (ht : ρ.trace = 1) (hs : (P*ρ).trace = 1) :
    ((1-P)*ρ).trace = 0 :=
  (congrArg Matrix.trace (one_sub_mul P ρ)).trans
    ((Matrix.trace_sub _ _).trans (sub_eq_zero.mpr (ht.trans hs.symm)))
lemma gram (P X : Op ι) (hp : P.conjTranspose = P) :
    P*(X*X.conjTranspose)*P = (P*X)*(P*X).conjTranspose :=
  (regroup P X X.conjTranspose).trans (congrArg ((P*X) * ·) (adj_prod P X hp).symm)
lemma null_gram (P X : Op ι) (hp : P.conjTranspose = P) (hi : P*P=P)
    (hz : (P*(X*X.conjTranspose)).trace = 0) : P*X = 0 :=
  Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    ((congrArg Matrix.trace (gram P X hp).symm).trans ((proj_trace _ _ hi).trans hz))
lemma supported_factor (P X : Op ι) (hp : P.conjTranspose = P) (hi : P*P=P)
    (hz : ((1-P)*(X*X.conjTranspose)).trace = 0) :
    P*(X*X.conjTranspose)=X*X.conjTranspose :=
  left_support _ _ _ (kill _ _ (null_gram _ _ (diff_adj P hp) (compl P hi) hz))
lemma from_factor (P ρ X : Op ι) (hp : P.conjTranspose = P) (hi : P*P=P)
    (hz : ((1-P)*ρ).trace = 0) (he : ρ = X*X.conjTranspose) : P*ρ=ρ :=
  he.symm ▸ supported_factor P X hp hi (he ▸ hz)
lemma supported (P ρ : Op ι) (hp : P.conjTranspose = P) (hi : P*P=P)
    (hr : ρ.PosSemidef) (hz : ((1-P)*ρ).trace = 0) : P*ρ*P=ρ :=
  let hl := (factor ρ hr).elim (fun X h => from_factor P ρ X hp hi hz h)
  support_both P ρ hl (adj_fixed P ρ hp hr.isHermitian hl)
lemma trace_swap (P O X : Op ι) : (O*(X*P)).trace = (P*(O*X)).trace :=
  Matrix.trace_mul_cycle' O X P

lemma rotate_trace (P O ρ : Op ι) : (O*(P*ρ*P)).trace = (P*O*P*ρ).trace :=
  (trace_swap P O (P*ρ)).trans (congrArg Matrix.trace (cycle_regroup P O ρ))
lemma trace_annihilated (X ρ : Op ι) (h : X = 0) : (X*ρ).trace = 0 := by
  subst h
  norm_num

lemma compression (P O ρ : Op ι) (hs : P*ρ*P=ρ) (ho : P*O*P=0) : (O*ρ).trace = 0 :=
  (congrArg (fun x => (O*x).trace) hs.symm).trans
    ((rotate_trace P O ρ).trans (trace_annihilated _ _ ho))
end Support
attribute [local simp] Fin.sum_univ_two Fintype.sum_prod_type sign half Matrix.one_apply
attribute [local simp] dotProduct Matrix.mulVec Matrix.trace Matrix.diag_apply Matrix.kroneckerMap_apply
attribute [local simp] Complex.star_def star_div₀

lemma unit_dot : sign ⬝ᵥ half = 1 := by norm_num
lemma real_eps_entries : (star (sign (0,0)) = sign (0,0) ∧ star (sign (0,1)) = sign (0,1)) ∧
    (star (sign (1,0)) = sign (1,0) ∧ star (sign (1,1)) = sign (1,1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
lemma eps_all : ∀ i j : Q, star (sign (i,j)) = sign (i,j) :=
  Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr real_eps_entries.1, Fin.forall_fin_two.mpr real_eps_entries.2⟩

lemma real_eps (i j : Q) : star (sign (i,j)) = sign (i,j) :=
  eps_all i j
lemma half_entry (x : ℂ) : x/2 = (1/2:ℂ)*x := by ring
lemma star_half_const : star (1/2:ℂ) = 1/2 := by norm_num

lemma star_sign : star sign = sign :=
  funext (fun p => real_eps p.1 p.2)
lemma half_scalar : half = (1/2 : ℂ) • sign :=
  funext (fun p => half_entry (sign p))
lemma scaled_sing : sing = (1/2 : ℂ) • vecMulVec sign sign :=
  (congrArg (fun x => vecMulVec x sign) half_scalar).trans (Matrix.smul_vecMulVec _ _ _)
lemma sign_outer_adj : (vecMulVec sign sign).conjTranspose = vecMulVec sign sign :=
  (Matrix.conjTranspose_vecMulVec sign sign).trans (congrArg₂ Matrix.vecMulVec star_sign star_sign)

lemma sing_adj : sing.conjTranspose = sing :=
  (congrArg Matrix.conjTranspose scaled_sing).trans
    ((Matrix.conjTranspose_smul _ _).trans
      ((congrArg₂ (fun (c : ℂ) (A : Op Pair) => c • A) star_half_const sign_outer_adj).trans scaled_sing.symm))
lemma sing_idem : sing * sing = sing :=
  (Matrix.vecMulVec_mul_vecMulVec half sign half sign).trans
    (congrArg (vecMulVec half) ((congrArg (fun c : ℂ => c • sign) unit_dot).trans (one_smul _ _)))
def tensor (A : Op Pair) (B : Op Q) := A ⊗ₖ B
lemma tensor_product (A C : Op Pair) (B D : Op Q) :
    tensor A B * tensor C D = tensor (A*C) (B*D) :=
  (Matrix.mul_kronecker_mul A C B D).symm
lemma tensor_three (A C E : Op Pair) (B D F : Op Q) :
    tensor A B * tensor C D * tensor E F = tensor (A*C*E) (B*D*F) :=
  (congrArg (· * tensor E F) (tensor_product A C B D)).trans (tensor_product _ _ _ _)

lemma proj_adj : proj.conjTranspose = proj :=
  (Matrix.conjTranspose_kronecker sing (1 : Op Q)).trans
    (congrArg₂ tensor sing_adj Matrix.conjTranspose_one)
lemma proj_idem : proj*proj = proj :=
  (tensor_product sing sing 1 1).trans (congrArg₂ tensor sing_idem (one_mul _))
lemma contract (v : Pair → ℂ) : sign ⬝ᵥ v = v (0,1) - v (1,0) := by simp [SageAudit.Exclusion.sign, Finset.sum_congr, Fintype.complete, Matrix.dotProduct_of_isEmpty, _root_.sub_eq_add_neg, Matrix.ext, _root_.dotProduct_comm, MulZeroClass.mul_zero, Matrix.cons_val_fin_one]
lemma upper (S : Op Q) :
    ((S ⊗ₖ (1 : Op Q)).mulVec half) (0,1) = S 0 0 * (1/2) := by norm_num
lemma lower (S : Op Q) :
    ((S ⊗ₖ (1 : Op Q)).mulVec half) (1,0) = S 1 1 * (-1/2) := by norm_num
lemma spin_tr (S : Op Q) : S 0 0 * (1/2) - S 1 1 * (-1/2) = S.trace / 2 := by
  (field_simp (disch := positivity) <;> ring)
  norm_num

lemma sing_spin (S : Op Q) :
    sign ⬝ᵥ ((S ⊗ₖ (1 : Op Q)).mulVec half) = S.trace / 2 :=
  (contract _).trans ((congrArg₂ (· - ·) (upper S) (lower S)).trans (spin_tr S))
lemma zero_outer (t : ℂ) (h : t = 0) : vecMulVec half (t • sign) = 0 := by
  subst h
  norm_num
lemma rank_one_formula (A : Op Pair) :
    sing * A * sing = vecMulVec half ((sign ⬝ᵥ (A.mulVec half)) • sign) :=
  (mul_assoc sing A sing).trans
    ((congrArg (sing * ·) (Matrix.mul_vecMulVec A half sign)).trans
      (Matrix.vecMulVec_mul_vecMulVec half sign (A.mulVec half) sign))

lemma rank_one_zero (A : Op Pair) (h : sign ⬝ᵥ (A.mulVec half) = 0) :
    sing * A * sing = 0 :=
  (rank_one_formula A).trans (zero_outer _ h)
lemma zero_spin (S : Op Q) (hS : S.trace = 0) :
    sing * (S ⊗ₖ (1 : Op Q)) * sing = 0 :=
  rank_one_zero _ ((sing_spin S).trans ((congrArg (· / 2) hS).trans (zero_div _)))
lemma sandwich (S M : Op Q) (hS : S.trace = 0) : proj * observable S M * proj = 0 :=
  (tensor_three sing (S ⊗ₖ (1 : Op Q)) sing 1 M 1).trans
    ((congrArg (fun X => tensor X (1*M*1)) (zero_spin S hS)).trans (Matrix.zero_kronecker _))

theorem singlet_support (ρ : Op (Pair × Q)) (hp : ρ.PosSemidef)
    (ht : ρ.trace = 1) (hs : (proj * ρ).trace = 1) :
    proj * ρ * proj = ρ :=
  supported proj ρ proj_adj proj_idem hp (deficit proj ρ ht hs)

theorem mixed_exclusion (ρ : Op (Pair × Q)) (S M : Op Q) (hS : S.trace = 0)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hs : (proj * ρ).trace = 1) :
    (observable S M * ρ).trace = 0 :=
  compression proj _ ρ (singlet_support ρ hp ht hs) (sandwich S M hS)
end SageAudit.Exclusion
