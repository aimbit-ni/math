-- SPDX-License-Identifier: MIT
import SageAudit.Records
noncomputable section
namespace SageAudit.Reflection
open Matrix SageAudit.Records
open scoped ComplexOrder
variable {n : ℕ}
def flip (Q U : Sq n) := U.conjTranspose * (Q - (1-Q)) * U
def reflect (Q U ρ : Sq n) := branch (flip Q U) 1 ρ
def coherence (Q U ρ : Sq n) := (Q*U) * ρ * ((1-Q)*U).conjTranspose

section RingFacts
variable {R : Type*} [Ring R]
lemma carry (A B U V : R) (h : U*V=1) :
    A*U*(V*B*U*1) = A*B*U := by grind (splits := 4) (ematch := 3)
lemma plus_phase (P : R) (h : P*P=P) : P*(P-(1-P)) = P := by grind [_root_.mul_sub, IsIdempotentElem.mul_one_sub_self, _root_.mul_one, IsStarProjection.mul_one_sub_self, _root_.sub_self, IsAddUnit.zero_sub_add_cancel, _root_.add_mul, IsAddUnit.add_zero_sub_cancel, _root_.sub_mul, Mathlib.Tactic.Linarith.eq_of_eq_of_eq, IsIdempotentElem.eq, Mathlib.Tactic.Algebra.add_eq_zero, _root_.add_zero, Mathlib.Tactic.CancelDenoms.sub_subst, _root_.one_mul, IsIdempotentElem.one_sub_mul_self]
lemma minus_phase (P : R) (h : P*P=P) : (1-P)*(P-(1-P)) = -(1-P) := by grind [_root_.mul_sub, IsIdempotentElem.mul_one_sub_self, _root_.mul_one, IsStarProjection.mul_one_sub_self, _root_.sub_self, IsAddUnit.zero_sub_add_cancel, _root_.add_mul, IsAddUnit.add_zero_sub_cancel, _root_.sub_mul, Mathlib.Tactic.Linarith.eq_of_eq_of_eq, IsIdempotentElem.eq, Mathlib.Tactic.Algebra.add_eq_zero, _root_.add_zero, Mathlib.Tactic.CancelDenoms.sub_subst, _root_.one_mul, IsIdempotentElem.one_sub_mul_self]
lemma assoc_four (A B F G X : R) : A*(F*X*G)*B = A*F*X*(G*B) := by grind (splits := 4) (ematch := 3)
lemma neg_both (A B X : R) : (-A)*X*(-B)=A*X*B := by norm_num
lemma neg_one_side (A B X : R) : A*X*(-B)=-(A*X*B) := by norm_num
end RingFacts
lemma fixed (Q U : Sq n) (hi : Q*Q=Q) (hr : U*U.conjTranspose=1) :
    Q*U*(flip Q U * 1) = Q*U :=
  (carry Q (Q-(1-Q)) U U.conjTranspose hr).trans (congrArg (· * U) (plus_phase _ hi))
lemma flipped (Q U : Sq n) (hi : Q*Q=Q) (hr : U*U.conjTranspose=1) :
    (1-Q)*U*(flip Q U * 1) = -((1-Q)*U) :=
  (carry (1-Q) (Q-(1-Q)) U U.conjTranspose hr).trans
    ((congrArg (· * U) (minus_phase _ hi)).trans (neg_mul _ _))
def block (A B X : Sq n) := A * X * B.conjTranspose
lemma pass (A B F X : Sq n) :
    block A B (F*X*F.conjTranspose) = block (A*F) (B*F) X :=
  (assoc_four A B.conjTranspose F F.conjTranspose X).trans
    (congrArg (A*F*X * ·) (Matrix.conjTranspose_mul B F).symm)
lemma hit_same (A F X : Sq n) (h : A*F=A) :
    block A A (F*X*F.conjTranspose) = block A A X :=
  (pass A A F X).trans (congrArg (fun Z => block Z Z X) h)
lemma block_minus (A B X : Sq n) : block (-A) (-B) X = block A B X :=
  (congrArg ((-A)*X * ·) (Matrix.conjTranspose_neg B)).trans (neg_both _ _ _)
lemma block_right (A B X : Sq n) : block A (-B) X = -block A B X :=
  (congrArg (A*X * ·) (Matrix.conjTranspose_neg B)).trans (neg_one_side _ _ _)

lemma miss_same (B F X : Sq n) (h : B*F= -B) :
    block B B (F*X*F.conjTranspose) = block B B X :=
  (pass B B F X).trans ((congrArg (fun Z => block Z Z X) h).trans (block_minus _ _ _))
lemma cross_neg (A B F X : Sq n) (ha : A*F=A) (hb : B*F= -B) :
    block A B (F*X*F.conjTranspose) = -block A B X :=
  (pass A B F X).trans ((congrArg₂ (fun Y Z => block Y Z X) ha hb).trans (block_right _ _ _))
lemma self_negative (Y : Sq n) (h : -Y=Y) : Y=0 :=
  Matrix.ext (fun i j => CharZero.neg_eq_self_iff.mp
    (congrArg (fun Z : Sq n => Z i j) h))

lemma distinct (A B F X : Sq n) (ha : A*F=A) (hb : B*F= -B) (hc : block A B X ≠ 0) :
    X ≠ F*X*F.conjTranspose :=
  fun e => hc (self_negative _ ((cross_neg A B F X ha hb).symm.trans
    (congrArg (block A B) e.symm)))
lemma other_trace (Q U ρ σ : Sq n) (hQ : Q.conjTranspose = Q)
    (hi : Q*Q=Q) (hl : U.conjTranspose * U = 1) (ht : ρ.trace = 1)
    (hf : flags Q U ρ = flags Q U σ) : σ.trace = 1 :=
  (flagged_trace Q U σ hQ hi hl).symm.trans
    ((congrArg Matrix.trace hf.symm).trans ((flagged_trace Q U ρ hQ hi hl).trans ht))

lemma reflected_density (Q U ρ : Sq n) (hQ : Q.conjTranspose = Q)
    (hi : Q*Q=Q) (hl : U.conjTranspose * U = 1) (hρ : density ρ)
    (hf : flags Q U ρ = flags Q U (reflect Q U ρ)) : density (reflect Q U ρ) :=
  ⟨hρ.1.mul_mul_conjTranspose_same (flip Q U * 1), other_trace Q U ρ _ hQ hi hl hρ.2 hf⟩

theorem coherent_obstruction (Q U ρ : Sq n) (hQ : Q.conjTranspose = Q)
    (hi : Q*Q = Q) (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (hρ : density ρ) (hc : coherence Q U ρ ≠ 0) :
    density (reflect Q U ρ) ∧ ρ ≠ reflect Q U ρ ∧
    branch Q U ρ = branch Q U (reflect Q U ρ) ∧ flags Q U ρ = flags Q U (reflect Q U ρ) ∧
    ¬recoverable (branch Q U) ∧ ¬recoverable (flags Q U) :=
  let h := fixed Q U hi hr
  let k := flipped Q U hi hr
  let he := (hit_same _ _ ρ h).symm
  let hf : flags Q U ρ = flags Q U (reflect Q U ρ) :=
    blocks_eq _ _ _ _ he (miss_same _ _ ρ k).symm
  let hp := reflected_density Q U ρ hQ hi hl hρ hf
  let hn := distinct _ _ _ ρ h k hc
  ⟨hp, hn, he, hf, loss (branch Q U) _ _ hρ hp hn he, loss (flags Q U) _ _ hρ hp hn hf⟩
end SageAudit.Reflection
