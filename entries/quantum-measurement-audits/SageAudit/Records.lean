-- SPDX-License-Identifier: MIT
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
noncomputable section
namespace SageAudit.Records
open Matrix
open scoped ComplexOrder
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n m : ℕ}
def density (ρ : Sq n) := ρ.PosSemidef ∧ ρ.trace = 1
def branch (Q U ρ : Sq n) := (Q * U) * ρ * (Q * U).conjTranspose
def flags (Q U ρ : Sq n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (branch Q U ρ) 0 0 (branch (1-Q) U ρ)
def weight (Q U ρ : Sq n) : ℝ := (branch Q U ρ).trace.re
def appendCell (w : Fin m → ℝ) (p : ℝ) : Option (Fin m) → ℝ
  | none => p
  | some i => w i
def memory (w : Fin m → ℝ) := Matrix.diagonal w
def updated (w : Fin m → ℝ) (Q U ρ : Sq n) :=
  Matrix.diagonal (appendCell w (weight Q U ρ))
def screen : Sq 2 := !![1,0;0,0]
def plus : Sq 2 := !![1/2,1/2;1/2,1/2]
def minus : Sq 2 := !![1/2,-1/2;-1/2,1/2]
def recoverable {α : Type} (f : Sq n → α) :=
  ∃ R : α → Sq n, ∀ ρ : Sq n, density ρ → R (f ρ) = ρ

attribute [local simp] Fin.sum_univ_two Fin.forall_fin_two Matrix.mul_apply Matrix.one_apply
lemma weight_nonneg (Q U ρ : Sq n) (hp : ρ.PosSemidef) : 0 ≤ weight Q U ρ :=
  (Complex.nonneg_iff.mp (hp.mul_mul_conjTranspose_same (Q * U)).trace_nonneg).1
lemma rank_count {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℝ) :
    (Matrix.diagonal z).rank = ∑ i, if z i ≠ 0 then 1 else 0 :=
  (Matrix.rank_diagonal z).trans ((Fintype.card_subtype _).trans (Finset.card_filter _ _))
lemma sum_append (w : Fin m → ℝ) (p : ℝ) :
    (∑ i, if appendCell w p i ≠ 0 then 1 else 0 : ℕ) =
    (if p ≠ 0 then 1 else 0) + ∑ i, if w i ≠ 0 then 1 else 0 :=
  Fintype.sum_option (fun i => if appendCell w p i ≠ 0 then (1 : ℕ) else 0)
lemma rank_append (w : Fin m → ℝ) (p : ℝ) :
    (Matrix.diagonal (appendCell w p)).rank = (if p ≠ 0 then 1 else 0) + (memory w).rank :=
  (rank_count _).trans ((sum_append w p).trans
    (congrArg (fun z : ℕ => (if p ≠ 0 then 1 else 0) + z) (rank_count w).symm))
lemma count_step (p : ℝ) (hp : 0 ≤ p) (j k : ℕ) (h : k = (if p ≠ 0 then 1 else 0) + j) :
    j ≤ k ∧ (k = j + 1 ↔ 0 < p) ∧ (k = j ↔ p = 0) := by
      refine ⟨?_, ?_⟩
      · subst h
        omega
      · refine ⟨?_, ?_⟩
        · constructor
          · intro h1
            subst h
            grind (splits := 4) (ematch := 3)
          · intro h1
            subst h
            grind (splits := 4) (ematch := 3)
        · constructor
          · intro h1
            subst h
            grind (splits := 4) (ematch := 3)
          · intro h1
            subst h
            subst h1
            norm_num at *

lemma proj_density (A : Sq 2) (ha : A.conjTranspose * A = A) (ht : A.trace = 1) : density A :=
  ⟨ha ▸ Matrix.posSemidef_conjTranspose_mul_self A, ht⟩
attribute [local simp] screen plus minus branch Matrix.trace Matrix.diag_apply Fintype.sum_option appendCell
attribute [local simp] star_div₀ star_ofNat Complex.star_def

lemma conj_half : star (1/2:ℂ) = 1/2 := by norm_num
lemma conj_neg_half : star (-1/2:ℂ) = -1/2 := by norm_num
lemma half_diag : (1/2:ℂ)*(1/2)+(1/2)*(1/2) = 1/2 := by norm_num
attribute [local simp] conj_half conj_neg_half half_diag Complex.ext_iff

lemma plus_sq_entries : ((plus.conjTranspose * plus) 0 0 = plus 0 0 ∧ (plus.conjTranspose * plus) 0 1 = plus 0 1) ∧
    ((plus.conjTranspose * plus) 1 0 = plus 1 0 ∧ (plus.conjTranspose * plus) 1 1 = plus 1 1) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma plus_sq : ∀ i j, (plus.conjTranspose * plus) i j = plus i j :=
  Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr plus_sq_entries.1, Fin.forall_fin_two.mpr plus_sq_entries.2⟩
lemma minus_sq_entries : ((minus.conjTranspose * minus) 0 0 = minus 0 0 ∧ (minus.conjTranspose * minus) 0 1 = minus 0 1) ∧
    ((minus.conjTranspose * minus) 1 0 = minus 1 0 ∧ (minus.conjTranspose * minus) 1 1 = minus 1 1) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma minus_sq : ∀ i j, (minus.conjTranspose * minus) i j = minus i j :=
  Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr minus_sq_entries.1, Fin.forall_fin_two.mpr minus_sq_entries.2⟩
lemma plus_trace : plus.trace = 1 := by norm_num
lemma minus_trace : minus.trace = 1 := by norm_num
lemma different : plus 0 1 ≠ minus 0 1 := by
  intro h
  norm_num at *
lemma hit_entries : (branch screen 1 plus 0 0 = branch screen 1 minus 0 0 ∧ branch screen 1 plus 0 1 = branch screen 1 minus 0 1) ∧
    (branch screen 1 plus 1 0 = branch screen 1 minus 1 0 ∧ branch screen 1 plus 1 1 = branch screen 1 minus 1 1) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma hit : ∀ i j, branch screen 1 plus i j = branch screen 1 minus i j :=
  Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr hit_entries.1, Fin.forall_fin_two.mpr hit_entries.2⟩
lemma miss_entries : (branch (1-screen) 1 plus 0 0 = branch (1-screen) 1 minus 0 0 ∧ branch (1-screen) 1 plus 0 1 = branch (1-screen) 1 minus 0 1) ∧
    (branch (1-screen) 1 plus 1 0 = branch (1-screen) 1 minus 1 0 ∧ branch (1-screen) 1 plus 1 1 = branch (1-screen) 1 minus 1 1) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma miss : ∀ i j, branch (1-screen) 1 plus i j = branch (1-screen) 1 minus i j :=
  Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr miss_entries.1, Fin.forall_fin_two.mpr miss_entries.2⟩

lemma blocks_eq (A B C D : Sq n) (h : A = B) (k : C = D) :
    Matrix.fromBlocks A (0 : Sq n) (0 : Sq n) C = Matrix.fromBlocks B 0 0 D := by
      subst h
      subst k
      rfl
lemma loss {α : Type} (f : Sq n → α) (a b : Sq n) (ha : density a) (hb : density b)
    (hn : a ≠ b) (he : f a = f b) : ¬ recoverable f := by
      intro h
      grind [SageAudit.Records.recoverable]
lemma blocks_trace (A B : Sq n) : (Matrix.fromBlocks A (0 : Sq n) (0 : Sq n) B).trace =
    A.trace + B.trace := by norm_num
section Algebra
variable {A : Type*} [Ring A]
lemma compl_sq (p : A) (h : p*p=p) : (1-p)*(1-p)=1-p :=
  IsIdempotentElem.one_sub (a := p) h
lemma block_product (x p u : A) (h : p*p=p) : x*p*(p*u) = x*p*u := by grind (splits := 4) (ematch := 3)
lemma block_total (x p u : A) (h : x*u=1) : x*p*u + x*(1-p)*u = 1 := by grind [_root_.mul_sub, IsIdempotentElem.mul_one_sub_self, _root_.mul_one, IsStarProjection.mul_one_sub_self, _root_.sub_self, IsAddUnit.zero_sub_add_cancel, _root_.add_mul, IsAddUnit.add_zero_sub_cancel, _root_.sub_mul, Mathlib.Tactic.Linarith.eq_of_eq_of_eq, IsIdempotentElem.eq, Mathlib.Tactic.Algebra.add_eq_zero, _root_.add_zero, Mathlib.Tactic.CancelDenoms.sub_subst, _root_.one_mul, IsIdempotentElem.one_sub_mul_self]
lemma total_act (x y z : A) (h : x+y=1) : x*z+y*z=z :=
  (add_mul x y z).symm.trans ((congrArg (· * z) h).trans (one_mul z))
end Algebra
lemma adj_complement (Q : Sq n) (hQ : Q.conjTranspose = Q) : (1-Q).conjTranspose = 1-Q := by norm_num [*]
lemma adj_product (Q U : Sq n) (hQ : Q.conjTranspose = Q) :
    (Q*U).conjTranspose = U.conjTranspose * Q := by norm_num [*]
lemma compress (Q U : Sq n) (hQ : Q.conjTranspose = Q) (hi : Q*Q=Q) :
    (Q*U).conjTranspose * (Q*U) = U.conjTranspose * Q * U :=
  (congrArg (· * (Q*U)) (adj_product Q U hQ)).trans (block_product _ _ _ hi)

lemma complement_square (Q : Sq n) (hi : Q * Q = Q) : (1-Q) * (1-Q) = 1-Q :=
  compl_sq Q hi
lemma complete (Q U : Sq n) (hQ : Q.conjTranspose = Q) (hi : Q * Q = Q)
    (hU : U.conjTranspose * U = 1) :
    (Q*U).conjTranspose * (Q*U) + ((1-Q)*U).conjTranspose * ((1-Q)*U) = 1 :=
  (congrArg₂ (· + ·) (compress Q U hQ hi)
    (compress (1-Q) U (adj_complement Q hQ) (complement_square Q hi))).trans
      (block_total _ _ _ hU)
lemma two_traces (A B ρ : Sq n) (h : A.conjTranspose * A + B.conjTranspose * B = 1) :
    (A*ρ*A.conjTranspose).trace + (B*ρ*B.conjTranspose).trace = ρ.trace :=
  (congrArg₂ (· + ·) (Matrix.trace_mul_cycle A ρ A.conjTranspose)
    (Matrix.trace_mul_cycle B ρ B.conjTranspose)).trans
    ((Matrix.trace_add _ _).symm.trans (congrArg Matrix.trace (total_act _ _ ρ h)))

theorem fresh_record (w : Fin m → ℝ) (Q U ρ : Sq n) (hρ : density ρ) :
    (memory w).rank ≤ (updated w Q U ρ).rank ∧
    ((updated w Q U ρ).rank = (memory w).rank + 1 ↔ 0 < (branch Q U ρ).trace.re) ∧
    ((updated w Q U ρ).rank = (memory w).rank ↔ (branch Q U ρ).trace.re = 0) :=
  count_step _ (weight_nonneg Q U ρ hρ.1) _ _ (rank_append w _)

theorem collision :
    density plus ∧ density minus ∧ plus ≠ minus ∧
    branch screen 1 plus = branch screen 1 minus ∧ flags screen 1 plus = flags screen 1 minus :=
  let h := Matrix.ext hit
  ⟨proj_density plus (Matrix.ext plus_sq) plus_trace, proj_density minus (Matrix.ext minus_sq) minus_trace,
    fun e => different (congrArg (fun M : Sq 2 => M 0 1) e), h,
    blocks_eq _ _ _ _ h (Matrix.ext miss)⟩

theorem no_physical_recovery :
    ¬recoverable (branch screen 1) ∧ ¬recoverable (flags screen 1) :=
  let h := collision
  ⟨loss _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1, loss _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.2⟩

theorem flagged_trace (Q U ρ : Sq n) (hQ : Q.conjTranspose = Q)
    (hi : Q * Q = Q) (hU : U.conjTranspose * U = 1) :
    (flags Q U ρ).trace = ρ.trace :=
  (blocks_trace (branch Q U ρ) (branch (1-Q) U ρ)).trans
    (two_traces _ _ ρ (complete Q U hQ hi hU))
end SageAudit.Records

namespace SageAudit.Records
open Matrix
open scoped ComplexOrder
variable {n m : ℕ}
def stored (A : Fin m → Sq n) (Q U ρ : Sq n) : Option (Fin m) → Sq n
  | none => branch Q U ρ
  | some i => A i
def joint {ι : Type*} [DecidableEq ι] (A : ι → Sq n) :
    Matrix (ι × Fin n) (ι × Fin n) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then A x.1 x.2 y.2 else 0
def readMemory {ι : Type*} (D : Matrix (ι × Fin n) (ι × Fin n) ℂ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (∑ x : Fin n, D (i,x) (j,x)).re

def weights {ι : Type*} (A : ι → Sq n) := fun i => (A i).trace.re
attribute [local simp] readMemory joint weights Matrix.diagonal_apply Matrix.trace
lemma read_diag {ι : Type*} [DecidableEq ι] (A : ι → Sq n) (i : ι) :
    readMemory (joint A) i i = (Matrix.diagonal (weights A)) i i := by norm_num
lemma read_cross {ι : Type*} [DecidableEq ι] (A : ι → Sq n) (i j : ι) (h : i ≠ j) :
    readMemory (joint A) i j = (Matrix.diagonal (weights A)) i j := by norm_num [*]
lemma reduced {ι : Type*} [DecidableEq ι] (A : ι → Sq n) :
    readMemory (joint A) = Matrix.diagonal (weights A) :=
  Matrix.ext (fun i j => (eq_or_ne i j).elim (fun h => h ▸ read_diag A i) (read_cross A i j))
lemma on_none (A : Fin m → Sq n) (Q U ρ : Sq n) :
    weights (stored A Q U ρ) none = appendCell (weights A) (weight Q U ρ) none := by rfl
lemma on_some (A : Fin m → Sq n) (Q U ρ : Sq n) (i : Fin m) :
    weights (stored A Q U ρ) (some i) = appendCell (weights A) (weight Q U ρ) (some i) := by rfl

lemma written_weights (A : Fin m → Sq n) (Q U ρ : Sq n) :
    weights (stored A Q U ρ) = appendCell (weights A) (weight Q U ρ) :=
  funext (fun i => Option.rec (motive := fun j =>
    weights (stored A Q U ρ) j = appendCell (weights A) (weight Q U ρ) j)
      (on_none A Q U ρ) (on_some A Q U ρ) i)
lemma written (A : Fin m → Sq n) (Q U ρ : Sq n) :
    readMemory (joint (stored A Q U ρ)) = updated (weights A) Q U ρ :=
  (reduced _).trans (congrArg Matrix.diagonal (written_weights A Q U ρ))

lemma ranks_transport (a b c d : ℕ) (p : ℝ) (ha : a=c) (hb : b=d)
    (h : c ≤ d ∧ (d = c+1 ↔ 0 < p) ∧ (d = c ↔ p = 0)) :
    a ≤ b ∧ (b = a+1 ↔ 0 < p) ∧ (b = a ↔ p = 0) := by
      refine ⟨?_, ?_⟩
      · subst ha
        subst hb
        obtain ⟨ha, hb⟩ := h
        obtain ⟨hba, hbb⟩ := hb
        assumption
      · refine ⟨?_, ?_⟩
        · constructor
          · intro h1
            subst ha
            subst hb
            subst h1
            obtain ⟨ha, hb⟩ := h
            obtain ⟨hba, hbb⟩ := hb
            grind (splits := 4) (ematch := 3)
          · intro h1
            subst ha
            subst hb
            obtain ⟨ha, hb⟩ := h
            obtain ⟨hba, hbb⟩ := hb
            (open Classical in (have pp0 : ((if (0 < p) then 1 else 0)) % 2 = 1 := (by have ph := h1; by_cases pc0 : (0 < p) <;> simp [pc0] at ph ⊢); have pp1 : ((if (0 < p) then 1 else 0) + (if (b = a + 1) then 1 else 0)) % 2 = 0 := (by have ph := hba; by_cases pc0 : (0 < p) <;> by_cases pc1 : (b = a + 1) <;> simp [pc0, pc1] at ph ⊢); have pgoal : ((if (b = a + 1) then 1 else 0)) % 2 = 1 := (by omega); by_cases pgc0 : (b = a + 1) <;> simp [pgc0] at pgoal ⊢))
        · constructor
          · intro h1
            subst ha
            subst hb
            subst h1
            obtain ⟨ha, hb⟩ := h
            obtain ⟨hba, hbb⟩ := hb
            grind (splits := 4) (ematch := 3)
          · intro h1
            subst ha
            subst hb
            subst h1
            obtain ⟨ha, hb⟩ := h
            obtain ⟨hba, hbb⟩ := hb
            norm_num [*]

theorem reduced_record_rank (A : Fin m → Sq n) (Q U ρ : Sq n) (hρ : density ρ) :
    let before := readMemory (joint A)
    let after := readMemory (joint (stored A Q U ρ))
    before.rank ≤ after.rank ∧
    (after.rank = before.rank + 1 ↔ 0 < (branch Q U ρ).trace.re) ∧
    (after.rank = before.rank ↔ (branch Q U ρ).trace.re = 0) :=
  ranks_transport _ _ _ _ _ (congrArg Matrix.rank (reduced A))
    (congrArg Matrix.rank (written A Q U ρ)) (fresh_record (weights A) Q U ρ hρ)
end SageAudit.Records
