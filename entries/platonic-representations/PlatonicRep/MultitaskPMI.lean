-- SPDX-License-Identifier: MIT
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Multitask identifiability, whitening and the contrastive PMI kernel

Linear tasks with spanning task vectors determine a representation up to an invertible linear map,
and whitening on a common sample reduces that map to an orthogonal one. For the pairwise binary NCE
risk the optimal score is the log-odds score. The module derives the kernel of a pointwise optimal
encoder and an obstruction to its existence.
-/

open Matrix

namespace PlatonicRep.MultitaskPMI

/-- A representation of the inputs `α` by `d` real features. -/
abbrev Rep (α : Type*) (d : ℕ) := α → (Fin d → ℝ)

/-- Inner-product kernel induced by a representation. -/
def repKernel {α : Type*} {d : ℕ} (f : Rep α d) (x y : α) : ℝ := f x ⬝ᵥ f y

/-- Two-sided orthogonality of a real square matrix. -/
def IsOrthogonal {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ Q * Qᵀ = 1

/-- The matrix whose rows are the features of `n` sample points. -/
def featureMatrix {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α) :
    Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i => f (pts i)

/-- A linear readout of `f` solves the scalar task `t` without error. -/
def Solves {α : Type*} {d : ℕ} (f : Rep α d) (t : α → ℝ) : Prop :=
  ∃ w : Fin d → ℝ, ∀ x, w ⬝ᵥ f x = t x

/-- All `d`-dimensional representations that solve every task of a family. -/
def solutionSet {α : Type*} (d : ℕ) (T : Set (α → ℝ)) : Set (Rep α d) :=
  {f | ∀ t ∈ T, Solves f t}

/-! ### Multitask scaling -/

/-- More tasks admit fewer representations. -/
theorem solutionSet_antitone {α : Type*} (d : ℕ) {T₁ T₂ : Set (α → ℝ)} (h : T₁ ⊆ T₂) :
    solutionSet d T₂ ⊆ solutionSet d T₁ := by grind [solutionSet]

private lemma mulVec_assoc_split {l m n : ℕ} (M : Matrix (Fin l) (Fin m) ℝ) (N : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) : (M * N) *ᵥ v = M *ᵥ (N *ᵥ v) := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]

private lemma vecMul_assoc_split {l m n : ℕ} (M : Matrix (Fin l) (Fin m) ℝ) (N : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin l → ℝ) : v ᵥ* (M * N) = (v ᵥ* M) ᵥ* N := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]

private lemma mulVec_assoc_join {l m n : ℕ} (M : Matrix (Fin l) (Fin m) ℝ) (N : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) : M *ᵥ (N *ᵥ v) = (M * N) *ᵥ v := by exact mulVec_mulVec v M N

private lemma mulVec_congr_vec {l m : ℕ} (M : Matrix (Fin l) (Fin m) ℝ) (v w : Fin m → ℝ) (h : v = w) :
    M *ᵥ w = M *ᵥ v := by
      funext x
      simp [h]

private lemma glue_trans3 {β : Type*} (a b c e : β) (h₁ : a = b) (h₂ : b = c) (h₃ : c = e) : a = e := by exact Eq.trans (Eq.trans h₁ h₂) h₃

private lemma glue_trans2 {β : Type*} (a b c : β) (h₁ : a = b) (h₂ : b = c) : a = c := by exact glue_trans3 a b c c h₁ h₂ rfl

private lemma normal_half {d m : ℕ} (U W : Matrix (Fin m) (Fin d) ℝ) (u v : Fin d → ℝ)
    (h : W *ᵥ u = U *ᵥ v) : (Uᵀ * U) *ᵥ v = Uᵀ *ᵥ (W *ᵥ u) := by exact glue_trans2 _ _ _ (mulVec_assoc_split _ U v) (mulVec_congr_vec _ _ _ h)

private lemma normal_vec {d m : ℕ} (U W : Matrix (Fin m) (Fin d) ℝ) (u v : Fin d → ℝ)
    (h : W *ᵥ u = U *ᵥ v) : (Uᵀ * U) *ᵥ v = (Uᵀ * W) *ᵥ u := by exact glue_trans2 _ _ _ (normal_half U W u v h) (mulVec_assoc_join _ W u)

private lemma eq_inv_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det)
    (v w : Fin d → ℝ) (h : M *ᵥ v = w) : v = M⁻¹ *ᵥ w := by aesop (add safe mulVec_mulVec)

private lemma eq_inv_aux {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det)
    (v u : Fin d → ℝ) (h : M *ᵥ v = N *ᵥ u) : v = M⁻¹ *ᵥ (N *ᵥ u) := by exact eq_inv_mulVec M hM v _ h

private lemma eq_inv_mul_mulVec {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det)
    (v u : Fin d → ℝ) (h : M *ᵥ v = N *ᵥ u) : v = (M⁻¹ * N) *ᵥ u := by exact glue_trans2 v _ _ (eq_inv_mulVec M hM v _ h) (mulVec_assoc_join _ N u)

private lemma decode_pt {d m : ℕ} (U W : Matrix (Fin m) (Fin d) ℝ) (hU : IsUnit (Uᵀ * U).det)
    (v u : Fin d → ℝ) (h : W *ᵥ v = U *ᵥ u) : u = ((Uᵀ * U)⁻¹ * (Uᵀ * W)) *ᵥ v := by exact eq_inv_mul_mulVec _ _ hU u v (normal_vec U W v u h)

private lemma decode_linear {α : Type*} {d m : ℕ} (z f : Rep α d) (U : Matrix (Fin m) (Fin d) ℝ)
    (hU : IsUnit (Uᵀ * U).det) (W : Matrix (Fin m) (Fin d) ℝ)
    (hW : ∀ x, W *ᵥ f x = U *ᵥ z x) (x : α) :
    z x = ((Uᵀ * U)⁻¹ * (Uᵀ * W)) *ᵥ f x := by exact eq_inv_mul_mulVec _ _ hU _ _ (normal_vec U W _ _ (hW x))

private lemma mul_transpose_entry {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ) (i : Fin n)
    (j : Fin d) : (M * Bᵀ) i j = (B *ᵥ M i) j := by simp only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct, mul_comm]

private lemma featureMatrix_row {α : Type*} {n d : ℕ} (z : Rep α d) (a : Fin n → α) (i : Fin n) (j : Fin d) :
    featureMatrix z a i j = z (a i) j := by exact of_apply _ i j

private lemma featureMatrix_mul_entry {α : Type*} {n d : ℕ} (f : Rep α d) (a : Fin n → α)
    (B : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) (j : Fin d) :
    (B *ᵥ f (a i)) j = (featureMatrix f a * Bᵀ) i j := by
      rw [mul_transpose_entry]
      aesop (add safe mul_transpose_entry)

private lemma apply_congr {α : Type*} {d : ℕ} (z f : Rep α d) (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ x, z x = B *ᵥ f x) (x : α) (j : Fin d) : z x j = (B *ᵥ f x) j := by exact congrFun (hB x) j

private lemma featureMatrix_entry {α : Type*} {n d : ℕ} (z f : Rep α d) (a : Fin n → α)
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : ∀ x, z x = B *ᵥ f x) (i : Fin n) (j : Fin d) :
    featureMatrix z a i j = (featureMatrix f a * Bᵀ) i j := by exact glue_trans3 _ _ _ _ (featureMatrix_row z a i j) (apply_congr z f B hB _ j) (featureMatrix_mul_entry f a B i j)

private lemma mat_ext {n d : ℕ} (M N : Matrix (Fin n) (Fin d) ℝ) (h : ∀ i j, M i j = N i j) : M = N := by exact ext h

private lemma featureMatrix_entries {α : Type*} {n d : ℕ} (z f : Rep α d) (a : Fin n → α)
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : ∀ x, z x = B *ᵥ f x) :
    ∀ i j, featureMatrix z a i j = (featureMatrix f a * Bᵀ) i j := by apply featureMatrix_entry <;> assumption

private lemma fml_right {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (j : Fin d) :
    (B *ᵥ v) j = ∑ k, v k * B j k := by simp only [mulVec, dotProduct, mul_comm]

private lemma fml_left {α : Type*} {n d : ℕ} (f : Rep α d) (a : Fin n → α) (B : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) (j : Fin d) :
    (featureMatrix f a * Bᵀ) i j = ∑ k, f (a i) k * B j k := by exact Matrix.mul_apply

private lemma fml_z {α : Type*} {n d : ℕ} (z : Rep α d) (a : Fin n → α) (i : Fin n) (j : Fin d) (w : Fin d → ℝ) (h : z (a i) = w) :
    featureMatrix z a i j = w j := by
      subst h
      apply of_apply

private lemma fml_glue (x y z w : ℝ) (h : x = y) (h' : y = z) (h'' : w = z) : x = w := by exact by linarith

private lemma fml_pt {α : Type*} {n d : ℕ} (z f : Rep α d) (a : Fin n → α)
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : ∀ x, z x = B *ᵥ f x) (i : Fin n) (j : Fin d) :
    featureMatrix z a i j = (featureMatrix f a * Bᵀ) i j := by exact fml_glue _ _ _ _ (fml_z z a i j _ (hB _)) (fml_right B _ j) (fml_left f a B i j)

private lemma featureMatrix_linear {α : Type*} {n d : ℕ} (z f : Rep α d) (a : Fin n → α)
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : ∀ x, z x = B *ᵥ f x) :
    featureMatrix z a = featureMatrix f a * Bᵀ := by exact mat_ext _ _ (featureMatrix_entry z f a B hB)

private lemma det_mt {d : ℕ} (M B : Matrix (Fin d) (Fin d) ℝ) : (M * Bᵀ).det = M.det * B.det := by simp only [det_mul, det_transpose]

private lemma isUnit_right_factor (x y b : ℝ) (hx : IsUnit x) (h : x = y * b) : IsUnit b := by
  subst h
  exact isUnit_of_mul_isUnit_right ‹_›

private lemma det_congr {d : ℕ} (F X : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) (h : F = X) (h₂ : X.det = r) :
    F.det = r := by exact Eq.trans (congrArg (fun x => x.det) h) h₂

private lemma isUnit_det_of_mul {d : ℕ} (F M B : Matrix (Fin d) (Fin d) ℝ) (hF : IsUnit F.det)
    (h : F = M * Bᵀ) : IsUnit B.det := by
      subst h
      exact isUnit_right_factor (M * Bᵀ).det M.det B.det hF (det_mt M B)

private lemma dcu {d : ℕ} (F Z B : Matrix (Fin d) (Fin d) ℝ) (h : Z = F * Bᵀ) (hZ : IsUnit Z.det) : IsUnit B.det := by aesop (add safe det_mul)

private lemma decode_isUnit {α : Type*} {d : ℕ} (z f : Rep α d) (a : Fin d → α)
    (hZ : IsUnit (featureMatrix z a).det) (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ x, z x = B *ᵥ f x) : IsUnit B.det := by exact dcu _ _ B (featureMatrix_linear z f a B hB) hZ

private lemma mulVec_eq_of_rows {d m : ℕ} (W U : Matrix (Fin m) (Fin d) ℝ) (u v : Fin d → ℝ)
    (h : ∀ k, W k ⬝ᵥ u = U k ⬝ᵥ v) : W *ᵥ u = U *ᵥ v := by exact funext h

private lemma choose_readout {α : Type*} {d m : ℕ} (f : Rep α d) (t : Fin m → α → ℝ)
    (h : ∀ k, ∃ w : Fin d → ℝ, ∀ x, w ⬝ᵥ f x = t k x) :
    ∃ W : Fin m → (Fin d → ℝ), ∀ k x, W k ⬝ᵥ f x = t k x := by
      (
        obtain ⟨f1, hw⟩ := Classical.axiomOfChoice h
        exact ⟨f1, hw⟩
      )

private lemma solves_unfold {α : Type*} {d m : ℕ} (f : Rep α d) (t : Fin m → α → ℝ)
    (h : ∀ k, Solves f (t k)) : ∀ k, ∃ w : Fin d → ℝ, ∀ x, w ⬝ᵥ f x = t k x := by
      intro k
      rw [← Solves]
      aesop (add safe Solves)

private lemma rows_to_readout {α : Type*} {d m : ℕ} (z f : Rep α d) (U W : Matrix (Fin m) (Fin d) ℝ)
    (h : ∀ k x, W k ⬝ᵥ f x = U k ⬝ᵥ z x) : ∀ x, W *ᵥ f x = U *ᵥ z x := by
      (
        intro x
        exact mulVec_eq_of_rows W U _ _ fun k => h k x
      )

private lemma readout_ext {α : Type*} {d m : ℕ} (z f : Rep α d) (U W : Matrix (Fin m) (Fin d) ℝ)
    (h : ∀ k x, W k ⬝ᵥ f x = U k ⬝ᵥ z x) (x : α) : W *ᵥ f x = U *ᵥ z x := by
      funext x1
      tauto

private lemma exists_readout_aux {α : Type*} {d m : ℕ} (z f : Rep α d) (U : Matrix (Fin m) (Fin d) ℝ)
    (h : ∃ W : Matrix (Fin m) (Fin d) ℝ, ∀ k x, W k ⬝ᵥ f x = U k ⬝ᵥ z x) :
    ∃ W : Matrix (Fin m) (Fin d) ℝ, ∀ x, W *ᵥ f x = U *ᵥ z x := by
      (
        obtain ⟨W, h1⟩ := h
        exact ⟨W, rows_to_readout z f U W h1⟩
      )

private lemma exists_readout {α : Type*} {d m : ℕ} (z f : Rep α d) (U : Matrix (Fin m) (Fin d) ℝ)
    (hf : ∀ k, Solves f fun x => U k ⬝ᵥ z x) :
    ∃ W : Matrix (Fin m) (Fin d) ℝ, ∀ x, W *ᵥ f x = U *ᵥ z x := by exact exists_readout_aux z f U (choose_readout f _ hf)

private lemma decoder_pack {α : Type*} {d : ℕ} (z f : Rep α d) (B : Matrix (Fin d) (Fin d) ℝ)
    (h₁ : IsUnit B.det) (h₂ : ∀ x, z x = B *ᵥ f x) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B.det ∧ ∀ x, z x = B *ᵥ f x := by exact ⟨B, h₁, h₂⟩

private lemma dec_mk2 {α : Type*} {d : ℕ} (z f : Rep α d) (B : Matrix (Fin d) (Fin d) ℝ) (h : ∀ x, z x = B *ᵥ f x)
    (hdet : ∀ B : Matrix (Fin d) (Fin d) ℝ, (∀ x, z x = B *ᵥ f x) → IsUnit B.det) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B.det ∧ ∀ x, z x = B *ᵥ f x := by exact ⟨B, hdet B h, h⟩

private lemma decoder_of_readout {α : Type*} {d m : ℕ} (z f : Rep α d) (U W : Matrix (Fin m) (Fin d) ℝ)
    (hU : IsUnit (Uᵀ * U).det) (hW : ∀ x, W *ᵥ f x = U *ᵥ z x)
    (hdet : ∀ B : Matrix (Fin d) (Fin d) ℝ, (∀ x, z x = B *ᵥ f x) → IsUnit B.det) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B.det ∧ ∀ x, z x = B *ᵥ f x := by exact ⟨_, hdet _ (decode_linear z f U hU W hW), decode_linear z f U hU W hW⟩

private lemma exists_decoder_abs {α : Type*} {d m : ℕ} (z f : Rep α d) (U : Matrix (Fin m) (Fin d) ℝ)
    (hU : IsUnit (Uᵀ * U).det)
    (hdet : ∀ B : Matrix (Fin d) (Fin d) ℝ, (∀ x, z x = B *ᵥ f x) → IsUnit B.det)
    (h : ∃ W : Matrix (Fin m) (Fin d) ℝ, ∀ x, W *ᵥ f x = U *ᵥ z x) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B.det ∧ ∀ x, z x = B *ᵥ f x := by
      (
        obtain ⟨W, h1⟩ := h
        exact ⟨_, hdet _ (decode_linear z f U hU W h1), decode_linear z f U hU W h1⟩
      )

private lemma det_all {α : Type*} {d : ℕ} (z f : Rep α d) (a : Fin d → α)
    (hZ : IsUnit (featureMatrix z a).det) :
    ∀ B : Matrix (Fin d) (Fin d) ℝ, (∀ x, z x = B *ᵥ f x) → IsUnit B.det := by apply decode_isUnit <;> assumption

private lemma exdet {α : Type*} {d m : ℕ} {z f : Rep α d} {a : Fin d → α}
    (hZ : IsUnit (featureMatrix z a).det) {U : Matrix (Fin m) (Fin d) ℝ}
    (hU : IsUnit (Uᵀ * U).det) {W : Matrix (Fin m) (Fin d) ℝ} (hW : ∀ x, W *ᵥ f x = U *ᵥ z x) :
    IsUnit ((Uᵀ * U)⁻¹ * (Uᵀ * W)).det := by exact det_all z f a hZ _ (decode_linear z f U hU W hW)

private lemma exlin {α : Type*} {d m : ℕ} {z f : Rep α d} {U : Matrix (Fin m) (Fin d) ℝ}
    (hU : IsUnit (Uᵀ * U).det) {W : Matrix (Fin m) (Fin d) ℝ} (hW : ∀ x, W *ᵥ f x = U *ᵥ z x) :
    ∀ x, z x = ((Uᵀ * U)⁻¹ * (Uᵀ * W)) *ᵥ f x := by apply decode_linear <;> assumption

private lemma exdW {α : Type*} {d m : ℕ} {z f : Rep α d} {a : Fin d → α}
    (hZ : IsUnit (featureMatrix z a).det) {U : Matrix (Fin m) (Fin d) ℝ}
    (hU : IsUnit (Uᵀ * U).det) {W : Matrix (Fin m) (Fin d) ℝ} (hW : ∀ x, W *ᵥ f x = U *ᵥ z x) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B.det ∧ ∀ x, z x = B *ᵥ f x := by exact ⟨_, exdet hZ hU hW, exlin hU hW⟩

private lemma exd1 {α : Type*} {d m : ℕ} {z f : Rep α d} {a : Fin d → α}
    (hZ : IsUnit (featureMatrix z a).det) {U : Matrix (Fin m) (Fin d) ℝ}
    (hU : IsUnit (Uᵀ * U).det) (h : ∃ W : Matrix (Fin m) (Fin d) ℝ, ∀ x, W *ᵥ f x = U *ᵥ z x) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B.det ∧ ∀ x, z x = B *ᵥ f x := by
      (
        obtain ⟨W, h1⟩ := h
        exact ⟨_, exdet hZ hU h1, exlin hU h1⟩
      )

private lemma exr {α : Type*} {d m : ℕ} {z f : Rep α d} {U : Matrix (Fin m) (Fin d) ℝ}
    (hf : ∀ k, Solves f fun x => U k ⬝ᵥ z x) :
    ∃ W : Matrix (Fin m) (Fin d) ℝ, ∀ x, W *ᵥ f x = U *ᵥ z x := by exact exists_readout_aux z f U (choose_readout f _ hf)

private lemma exd_glue {α : Type*} {d m : ℕ} {z f : Rep α d} {a : Fin d → α}
    (hZ : IsUnit (featureMatrix z a).det) {U : Matrix (Fin m) (Fin d) ℝ}
    (hU : IsUnit (Uᵀ * U).det) (h : ∃ W : Matrix (Fin m) (Fin d) ℝ, ∀ x, W *ᵥ f x = U *ᵥ z x) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B.det ∧ ∀ x, z x = B *ᵥ f x := by
      (
        obtain ⟨W, h1⟩ := h
        exact ⟨_, exdet hZ hU h1, exlin hU h1⟩
      )

private lemma exu_r {α : Type*} {d m : ℕ} {z f : Rep α d} {U : Matrix (Fin m) (Fin d) ℝ}
    (h : ∀ k, ∃ w : Fin d → ℝ, ∀ x, w ⬝ᵥ f x = U k ⬝ᵥ z x) :
    ∃ W : Matrix (Fin m) (Fin d) ℝ, ∀ x, W *ᵥ f x = U *ᵥ z x := by exact exists_readout_aux z f U (choose_readout f _ h)

private lemma exu_w {α : Type*} {d m : ℕ} {z f : Rep α d} {a : Fin d → α} {U W : Matrix (Fin m) (Fin d) ℝ}
    (h : ∀ x, W *ᵥ f x = U *ᵥ z x) (hZ : IsUnit (featureMatrix z a).det)
    (hU : IsUnit (Uᵀ * U).det) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B.det ∧ ∀ x, z x = B *ᵥ f x := by exact ⟨_, exdet hZ hU h, exlin hU h⟩

/-- Some invertible matrix decodes the features `f` back to the latent `z`. -/
def HasDecoder {α : Type*} {d : ℕ} (z f : Rep α d) : Prop :=
  ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B.det ∧ ∀ x, z x = B *ᵥ f x

private lemma hdc1 {α : Type*} {d m : ℕ} {z f : Rep α d} {a : Fin d → α}
    (hZ : IsUnit (featureMatrix z a).det) {U : Matrix (Fin m) (Fin d) ℝ}
    (hU : IsUnit (Uᵀ * U).det) (h : ∃ W : Matrix (Fin m) (Fin d) ℝ, ∀ x, W *ᵥ f x = U *ᵥ z x) :
    HasDecoder z f := by apply exd_glue <;> assumption

private lemma hdc2 {α : Type*} {d m : ℕ} {z f : Rep α d} {a : Fin d → α}
    (hZ : IsUnit (featureMatrix z a).det) {U : Matrix (Fin m) (Fin d) ℝ}
    (hU : IsUnit (Uᵀ * U).det) (hf : ∀ k, Solves f fun x => U k ⬝ᵥ z x) :
    HasDecoder z f := by exact hdc1 hZ hU (exr hf)

private lemma exists_decoder {α : Type*} {d m : ℕ} (z f : Rep α d) (a : Fin d → α)
    (hZ : IsUnit (featureMatrix z a).det) (U : Matrix (Fin m) (Fin d) ℝ)
    (hU : IsUnit (Uᵀ * U).det) (hf : ∀ k, Solves f fun x => U k ⬝ᵥ z x) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B.det ∧ ∀ x, z x = B *ᵥ f x := by apply hdc2 <;> assumption

private lemma isUnit_inv_mul_det {d : ℕ} (B₁ B₂ : Matrix (Fin d) (Fin d) ℝ) (h₁ : IsUnit B₁.det)
    (h₂ : IsUnit B₂.det) : IsUnit (B₂⁻¹ * B₁).det := by aesop (add safe det_mul)

private lemma decoders_agree {α : Type*} {d : ℕ} (z f g : Rep α d) (B₁ B₂ : Matrix (Fin d) (Fin d) ℝ)
    (hf : ∀ x, z x = B₁ *ᵥ f x) (hg : ∀ x, z x = B₂ *ᵥ g x) (x : α) :
    B₂ *ᵥ g x = B₁ *ᵥ f x := by exact Eq.trans (hg x).symm (hf x)

private lemma relation_pointwise {α : Type*} {d : ℕ} (z f g : Rep α d) (B₁ B₂ : Matrix (Fin d) (Fin d) ℝ)
    (h₂ : IsUnit B₂.det) (hf : ∀ x, z x = B₁ *ᵥ f x) (hg : ∀ x, z x = B₂ *ᵥ g x) :
    ∀ x, g x = (B₂⁻¹ * B₁) *ᵥ f x := by
      (
        intro x
        exact eq_inv_mul_mulVec B₂ B₁ h₂ _ _ (decoders_agree z f g B₁ B₂ hf hg x)
      )

private lemma relation_of_decoders {α : Type*} {d : ℕ} (z f g : Rep α d) (B₁ B₂ : Matrix (Fin d) (Fin d) ℝ)
    (h₁ : IsUnit B₁.det) (h₂ : IsUnit B₂.det) (hf : ∀ x, z x = B₁ *ᵥ f x)
    (hg : ∀ x, z x = B₂ *ᵥ g x) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, IsUnit A.det ∧ ∀ x, g x = A *ᵥ f x := by exact ⟨_, isUnit_inv_mul_det B₁ B₂ h₁ h₂, relation_pointwise z f g B₁ B₂ h₂ hf hg⟩

private lemma identifiability_aux {α : Type*} {d : ℕ} (z f g : Rep α d)
    (h₁ : ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B.det ∧ ∀ x, z x = B *ᵥ f x)
    (h₂ : ∃ B : Matrix (Fin d) (Fin d) ℝ, IsUnit B.det ∧ ∀ x, z x = B *ᵥ g x) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, IsUnit A.det ∧ ∀ x, g x = A *ᵥ f x := by
      (
        obtain ⟨B, h₁1, h₁2⟩ := h₁
        obtain ⟨B1, h₂1, h₂2⟩ := h₂
        exact ⟨_, isUnit_inv_mul_det B B1 h₁1 h₂1, relation_pointwise z f g B B1 h₂1 h₁2 h₂2⟩
      )

/-- An invertible matrix carries the features `f` to the features `g`. -/
def LinearlyRelated {α : Type*} {d : ℕ} (f g : Rep α d) : Prop :=
  ∃ A : Matrix (Fin d) (Fin d) ℝ, IsUnit A.det ∧ ∀ x, g x = A *ᵥ f x

private lemma lrel1 {α : Type*} {d : ℕ} {z f g : Rep α d} (h₁ : HasDecoder z f) (h₂ : HasDecoder z g) :
    LinearlyRelated f g := by apply identifiability_aux <;> assumption

private lemma lrel2 {α : Type*} {d m : ℕ} {z f g : Rep α d} {a : Fin d → α}
    (hZ : IsUnit (featureMatrix z a).det) {U : Matrix (Fin m) (Fin d) ℝ}
    (hU : IsUnit (Uᵀ * U).det) (hf : ∀ k, Solves f fun x => U k ⬝ᵥ z x)
    (hg : ∀ k, Solves g fun x => U k ⬝ᵥ z x) : LinearlyRelated f g := by exact lrel1 (hdc2 hZ hU hf) (hdc2 hZ hU hg)

/-- **Full-rank multitask identifiability.** If `m` linear world tasks have spanning task vectors
and the world state has `d` spanning anchors, two representations that solve all tasks agree up to
an invertible linear map, on every input. -/
theorem multitask_linear_identifiability {α : Type*} {d m : ℕ} (z f g : Rep α d) (a : Fin d → α)
    (hZ : IsUnit (featureMatrix z a).det) (U : Matrix (Fin m) (Fin d) ℝ)
    (hU : IsUnit (Uᵀ * U).det) (hf : ∀ k, Solves f fun x => U k ⬝ᵥ z x)
    (hg : ∀ k, Solves g fun x => U k ⬝ᵥ z x) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, IsUnit A.det ∧ ∀ x, g x = A *ᵥ f x := by apply PlatonicRep.MultitaskPMI.lrel2 <;> assumption

/-! ### Whitening upgrades `GL_d` to `O(d)` -/

/-- Uncentered empirical second moment `∑ₛ f(xₛ) f(xₛ)ᵀ`. -/
def secondMoment {α : Type*} {N d : ℕ} (f : Rep α d) (pts : Fin N → α) :
    Matrix (Fin d) (Fin d) ℝ := ∑ s, vecMulVec (f (pts s)) (f (pts s))

private lemma vecMulVec_linear {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    vecMulVec (A *ᵥ v) (A *ᵥ v) = A * vecMulVec v v * Aᵀ := by simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

private lemma moment_vec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) (h : u = A *ᵥ v) :
    vecMulVec u u = A * vecMulVec v v * Aᵀ := by
      subst h
      apply vecMulVec_linear

private lemma moment_term {α : Type*} {d : ℕ} (f g : Rep α d) (A : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ x, g x = A *ᵥ f x) (x : α) :
    vecMulVec (g x) (g x) = A * vecMulVec (f x) (f x) * Aᵀ := by exact moment_vec A _ _ (h x)

private lemma moment_pull {N d : ℕ} (V : Fin N → Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∑ s, A * V s * Aᵀ = A * (∑ s, V s) * Aᵀ := by simp only [Matrix.mul_sum, Matrix.sum_mul]

private lemma moment_sum {α : Type*} {N d : ℕ} (f g : Rep α d) (pts : Fin N → α)
    (A : Matrix (Fin d) (Fin d) ℝ) (h : ∀ x, g x = A *ᵥ f x) :
    ∑ s, vecMulVec (g (pts s)) (g (pts s)) = ∑ s, A * vecMulVec (f (pts s)) (f (pts s)) * Aᵀ := by exact Finset.sum_congr rfl fun x a => moment_term f g A h _

private lemma secondMoment_linear {α : Type*} {N d : ℕ} (f g : Rep α d) (pts : Fin N → α)
    (A : Matrix (Fin d) (Fin d) ℝ) (h : ∀ x, g x = A *ᵥ f x) :
    secondMoment g pts = A * secondMoment f pts * Aᵀ := by exact glue_trans2 _ _ _ (moment_sum f g pts A h) (moment_pull _ A)

private lemma conj_smul_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    A * (c • (1 : Matrix (Fin d) (Fin d) ℝ)) * Aᵀ = c • (A * Aᵀ) := by
      ext i j
      simp

private lemma smc_entry {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (i j : Fin d) : (c • M) i j = c * M i j := by exact rfl

private lemma smc_congr {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) (h : X = Y) (i j : Fin d) : X i j = Y i j := by
  subst h
  exact Eq.refl (X i j)

private lemma smc_real (a b x y c : ℝ) (hc : 0 < c) (h : x = y) (hx : x = c * a) (hy : y = c * b) : a = b := by exact mul_left_cancel₀ (hc).ne' (by linear_combination h - hx + hy)

private lemma smc_pt {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (hc : 0 < c) (h : c • M = c • N) (i j : Fin d) :
    M i j = N i j := by exact smc_real _ _ _ _ c hc (smc_congr _ _ h i j) (smc_entry M c i j) rfl

private lemma smul_cancel {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (hc : 0 < c) (h : c • M = c • N) :
    M = N := by aesop (add safe smc_pt)

private lemma glue_trans_symm {β : Type*} (a b c : β) (h₁ : a = b) (h₂ : b = c) : c = a := by exact Eq.trans (Eq.symm h₂) (Eq.symm h₁)

private lemma mts_trans {β : Type*} (a b c : β) (h₁ : a = b) (h₂ : b = c) : a = c := by exact Eq.trans h₁ h₂

private lemma mts1 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (h : c • (1 : Matrix (Fin d) (Fin d) ℝ) = A * (c • (1 : Matrix (Fin d) (Fin d) ℝ)) * Aᵀ) :
    c • (1 : Matrix (Fin d) (Fin d) ℝ) = c • (A * Aᵀ) := by exact mts_trans _ _ _ h (conj_smul_one A c)

private lemma mts2 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (hc : 0 < c)
    (h : c • (1 : Matrix (Fin d) (Fin d) ℝ) = A * (c • (1 : Matrix (Fin d) (Fin d) ℝ)) * Aᵀ) :
    1 = A * Aᵀ := by exact smul_cancel _ _ c hc (mts1 A c h)

private lemma mts_symm {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) (h : X = Y) : Y = X := by
  ext i j
  simp [h]

private lemma mul_transpose_of_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (hc : 0 < c)
    (h : c • (1 : Matrix (Fin d) (Fin d) ℝ) = A * (c • (1 : Matrix (Fin d) (Fin d) ℝ)) * Aᵀ) :
    A * Aᵀ = 1 := by exact mts_symm _ _ (mts2 A c hc h)

private lemma subst_moment {d : ℕ} (G F I A : Matrix (Fin d) (Fin d) ℝ) (hG : G = I) (hF : F = I)
    (h : G = A * F * Aᵀ) : I = A * I * Aᵀ := by exact Eq.trans (Eq.trans (Eq.symm hG) h) (congrArg (fun x => x * Aᵀ) (congrArg (fun x => A * x) hF))

private lemma wmt1 {α : Type*} {N d : ℕ} {f g : Rep α d} {pts : Fin N → α}
    {A : Matrix (Fin d) (Fin d) ℝ} (h : ∀ x, g x = A *ᵥ f x) {c : ℝ}
    (hf : secondMoment f pts = c • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hg : secondMoment g pts = c • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    c • (1 : Matrix (Fin d) (Fin d) ℝ) = A * (c • (1 : Matrix (Fin d) (Fin d) ℝ)) * Aᵀ := by exact subst_moment _ _ _ A hg hf (secondMoment_linear f g pts A h)

private lemma whitening_mul_transpose {α : Type*} {N d : ℕ} (f g : Rep α d) (pts : Fin N → α)
    (A : Matrix (Fin d) (Fin d) ℝ) (h : ∀ x, g x = A *ᵥ f x) (c : ℝ) (hc : 0 < c)
    (hf : secondMoment f pts = c • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hg : secondMoment g pts = c • (1 : Matrix (Fin d) (Fin d) ℝ)) : A * Aᵀ = 1 := by exact mul_transpose_of_smul A c hc (wmt1 h hf hg)

private lemma transpose_mul_of_mul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (h : A * Aᵀ = 1) : Aᵀ * A = 1 := by exact (mul_eq_one_comm_of_card_eq _ _ _ (by omega)).2 h

private lemma whitening_transpose_mul {α : Type*} {N d : ℕ} (f g : Rep α d) (pts : Fin N → α)
    (A : Matrix (Fin d) (Fin d) ℝ) (h : ∀ x, g x = A *ᵥ f x) (c : ℝ) (hc : 0 < c)
    (hf : secondMoment f pts = c • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hg : secondMoment g pts = c • (1 : Matrix (Fin d) (Fin d) ℝ)) : Aᵀ * A = 1 := by exact transpose_mul_of_mul A (whitening_mul_transpose f g pts A h c hc hf hg)

/-- Two whitened models related by a linear map are related by an orthogonal one. -/
theorem whitening_forces_orthogonal {α : Type*} {N d : ℕ} (f g : Rep α d) (pts : Fin N → α)
    (A : Matrix (Fin d) (Fin d) ℝ) (h : ∀ x, g x = A *ᵥ f x) (c : ℝ) (hc : 0 < c)
    (hf : secondMoment f pts = c • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hg : secondMoment g pts = c • (1 : Matrix (Fin d) (Fin d) ℝ)) : IsOrthogonal A := by
      (
        unfold IsOrthogonal
        exact ⟨whitening_transpose_mul f g pts A h c hc hf hg, whitening_mul_transpose f g pts A h c hc hf hg⟩
      )

private lemma dotProduct_linear {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    (A *ᵥ u) ⬝ᵥ (A *ᵥ v) = u ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by simp only [dotProduct_mulVec, vecMul_mulVec]

private lemma rko {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : Aᵀ * A = 1) (u v : Fin d → ℝ) :
    (A *ᵥ u) ⬝ᵥ (A *ᵥ v) = u ⬝ᵥ v := by simp_all [dotProduct_mulVec, vecMul_mulVec]

private lemma rkglue {d : ℕ} (a b a' b' : Fin d → ℝ) (r : ℝ) (ha : a = a') (hb : b = b') (h : a' ⬝ᵥ b' = r) :
    a ⬝ᵥ b = r := by
      subst ha
      subst hb
      subst h
      exact Eq.refl (a ⬝ᵥ b)

private lemma repKernel_eq_of_orthogonal {α : Type*} {d : ℕ} (f g : Rep α d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : Aᵀ * A = 1) (h : ∀ x, g x = A *ᵥ f x) (x y : α) :
    repKernel g x y = repKernel f x y := by exact rkglue _ _ _ _ _ (h x) (h y) (rko A hA _ _)

/-- Whitening forces exact kernel convergence on all of `α`. -/
theorem whitening_kernel_convergence {α : Type*} {N d : ℕ} (f g : Rep α d) (pts : Fin N → α)
    (A : Matrix (Fin d) (Fin d) ℝ) (h : ∀ x, g x = A *ᵥ f x) (c : ℝ) (hc : 0 < c)
    (hf : secondMoment f pts = c • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hg : secondMoment g pts = c • (1 : Matrix (Fin d) (Fin d) ℝ)) (x y : α) :
    repKernel g x y = repKernel f x y := by exact repKernel_eq_of_orthogonal f g A (whitening_transpose_mul f g pts A h c hc hf hg) h x y

private lemma whitened_aux {α : Type*} {N d : ℕ} (f g : Rep α d) (pts : Fin N → α) (c : ℝ) (hc : 0 < c)
    (hwf : secondMoment f pts = c • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hwg : secondMoment g pts = c • (1 : Matrix (Fin d) (Fin d) ℝ))
    (h : ∃ A : Matrix (Fin d) (Fin d) ℝ, IsUnit A.det ∧ ∀ x, g x = A *ᵥ f x) (x y : α) :
    repKernel g x y = repKernel f x y := by
      (
        obtain ⟨A, h1, h2⟩ := h
        exact whitening_kernel_convergence f g pts A h2 c hc hwf hwg x y
      )

private lemma wlr {α : Type*} {N d : ℕ} {f g : Rep α d} {pts : Fin N → α} {c : ℝ}
    (h : LinearlyRelated f g) (hc : 0 < c)
    (hwf : secondMoment f pts = c • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hwg : secondMoment g pts = c • (1 : Matrix (Fin d) (Fin d) ℝ)) {x y : α} :
    repKernel g x y = repKernel f x y := by apply whitened_aux <;> assumption

/-- **Multitask + whitening.** Solving a full-rank task family and whitening on one common sample
forces equal kernels on all inputs. -/
theorem multitask_whitened_convergence {α : Type*} {N d m : ℕ} (z f g : Rep α d) (a : Fin d → α)
    (hZ : IsUnit (featureMatrix z a).det) (U : Matrix (Fin m) (Fin d) ℝ)
    (hU : IsUnit (Uᵀ * U).det) (hf : ∀ k, Solves f fun x => U k ⬝ᵥ z x)
    (hg : ∀ k, Solves g fun x => U k ⬝ᵥ z x) (pts : Fin N → α) (c : ℝ) (hc : 0 < c)
    (hwf : secondMoment f pts = c • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hwg : secondMoment g pts = c • (1 : Matrix (Fin d) (Fin d) ℝ)) (x y : α) :
    repKernel g x y = repKernel f x y := by exact wlr (lrel2 hZ hU hf hg) hc hwf hwg

/-! ### The contrastive optimum is the log-odds score -/

/-- Pairwise binary NCE risk with positive weight `p`, negative weight `q` and score `s`. -/
noncomputable def ncePairLoss (p q s : ℝ) : ℝ :=
  p * Real.log (1 + Real.exp (-s)) + q * Real.log (1 + Real.exp s)

private lemma one_add_exp_neg (s : ℝ) :
    1 + Real.exp (-s) = (1 + Real.exp s) / Real.exp s := by grind [Real.exp_neg, Real.exp_ne_zero]

private lemma ncePairLoss_eq (p q s : ℝ) :
    ncePairLoss p q s =
      p * Real.log ((1 + Real.exp s) / Real.exp s) + q * Real.log (1 + Real.exp s) := by simp only [ncePairLoss, one_add_exp_neg]

private lemma odds_ratio_left (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (1 + p / q) / (p / q) = (p + q) / p := by field_simp <;> ring

private lemma odds_ratio_right (p q : ℝ) (hq : 0 < q) : 1 + p / q = (p + q) / q := by field_simp <;> ring

private lemma exp_log_odds (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    Real.exp (Real.log (p / q)) = p / q := by exact Real.exp_log (by positivity)

private lemma loss_of_exp (p q s A B : ℝ) (h₁ : (1 + Real.exp s) / Real.exp s = A)
    (h₂ : 1 + Real.exp s = B) : ncePairLoss p q s = p * Real.log A + q * Real.log B := by
      subst h₁
      subst h₂
      apply ncePairLoss_eq

private lemma odds_left_sub (e r X : ℝ) (he : e = r) (h : (1 + r) / r = X) : (1 + e) / e = X := by exact Eq.trans (Eq.trans (congrArg (fun x => x / e) (congrArg (fun x => 1 + x) he)) (congrArg (fun x => (1 + r) / x) he)) h

private lemma odds_right_sub (e r X : ℝ) (he : e = r) (h : 1 + r = X) : 1 + e = X := by exact by linarith

private lemma odds_left_exp (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (1 + Real.exp (Real.log (p / q))) / Real.exp (Real.log (p / q)) = (p + q) / p := by exact odds_left_sub _ _ _ (exp_log_odds p q hp hq) (odds_ratio_left p q hp hq)

private lemma odds_right_exp (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    1 + Real.exp (Real.log (p / q)) = (p + q) / q := by exact odds_right_sub _ _ _ (exp_log_odds p q hp hq) (odds_ratio_right p q hq)

private lemma ncePairLoss_opt (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    ncePairLoss p q (Real.log (p / q)) =
      p * Real.log ((p + q) / p) + q * Real.log ((p + q) / q) := by exact loss_of_exp p q _ _ _ (odds_left_exp p q hp hq) (odds_right_exp p q hp hq)

private lemma log_div_of_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log (a / b) = Real.log a - Real.log b := by rw [Real.log_div] <;> positivity

private lemma div_mul_split (p r t : ℝ) : r / (p * t) = r / p / t := by field_simp

private lemma ratio_pos (p r : ℝ) (hp : 0 < p) (hr : 0 < r) : 0 < r / p := by exact by positivity

private lemma log_congr (x y z : ℝ) (h : x = y) (h₂ : Real.log y = z) : Real.log x = z := by exact Eq.trans (congrArg (fun x => Real.log x) h) h₂

private lemma log_div_mul (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) :
    Real.log (r / (p * t)) = Real.log (r / p) - Real.log t := by exact log_congr _ _ _ (div_mul_split p r t) (log_div_of_pos _ t (by positivity) ht)

private lemma glue_mul_sub (p x y w : ℝ) (h : w = x - y) : p * x - p * y = p * w := by linear_combination -1 * p * h

private lemma gibbs_log (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) :
    p * Real.log (r / p) - p * Real.log t = p * Real.log (r / (p * t)) := by exact glue_mul_sub p _ _ _ (log_div_mul p r t hp hr ht)

private lemma gibbs_rhs (p r t : ℝ) (hp : 0 < p) (ht : 0 < t) :
    r / t - p = p * (r / (p * t) - 1) := by field_simp

private lemma mul_log_le (p y : ℝ) (hp : 0 < p) (hy : 0 < y) :
    p * Real.log y ≤ p * (y - 1) := by exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) (le_of_lt hp)

private lemma mul_log_lt (p y : ℝ) (hp : 0 < p) (hy : 0 < y) (h1 : y ≠ 1) :
    p * Real.log y < p * (y - 1) := by exact mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hy h1) hp

private lemma gibbs_arg_pos (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) :
    0 < r / (p * t) := by exact by positivity

private lemma glue_sub_le (a b x y : ℝ) (h₁ : a = x) (h₂ : b = y) (h : x ≤ y) : a ≤ b := by exact le_of_le_of_eq (le_of_eq_of_le h₁ h) (Eq.symm h₂)

private lemma glue_sub_lt (a b x y : ℝ) (h₁ : a = x) (h₂ : b = y) (h : x < y) : a < b := by exact by linarith

private lemma gibbs_term (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) :
    p * Real.log (r / p) - p * Real.log t ≤ r / t - p := by
      have h_den2 : (0 : ℝ) < t := by linear_combination ht
      have h_den6 : (0 : ℝ) < p := by linear_combination hp
      have h_den7 : (0 : ℝ) < r := by linear_combination hr
      have h_f8 : (0 : ℝ) ≤ r * t⁻¹ * p⁻¹ - Real.log (r / p) + Real.log t - 1 := by have h_t := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < r / p by (have h_mul0 : (0 : ℝ) < r * p⁻¹ := (by linear_combination mul_pos hr (inv_pos.2 h_den6)); have h_id : r / p - (0 : ℝ) = r * p⁻¹ := (by ring); linarith only [h_mul0, h_id])) (show (0 : ℝ) < t by linear_combination ht)); rw [Real.log_div (ne_of_gt (show (0 : ℝ) < r / p by (have h_mul0 : (0 : ℝ) < r * p⁻¹ := (by linear_combination mul_pos hr (inv_pos.2 h_den6)); have h_id : r / p - (0 : ℝ) = r * p⁻¹ := (by ring); linarith only [h_mul0, h_id]))) (ne_of_gt (show (0 : ℝ) < t by linear_combination ht))] at h_t; linear_combination h_t
      have h_mul0 : (0 : ℝ) ≤ p * (r * t⁻¹ * p⁻¹ - Real.log (r / p) + Real.log t - 1) := by linear_combination mul_nonneg (le_of_lt hp) h_f8
      have h_id : r / t - p - (p * Real.log (r / p) - p * Real.log t) = p * (r * t⁻¹ * p⁻¹ - Real.log (r / p) + Real.log t - 1) := by linear_combination -(r * t⁻¹) * mul_inv_cancel₀ (ne_of_gt h_den6)
      linarith only [h_mul0, h_id]

private lemma gibbs_ne_one (p r t : ℝ) (hp : 0 < p) (ht : 0 < t) (hne : r ≠ p * t) :
    r / (p * t) ≠ 1 := by
      intro h0
      exact (sub_ne_zero.2 hne) (by linear_combination p * t * h0 - r * mul_inv_cancel₀ (show p ≠ 0 from (hp).ne') - r * p * p⁻¹ * mul_inv_cancel₀ (show t ≠ 0 from (ht).ne'))

private lemma gibbs_core_strict (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) (hne : r ≠ p * t) :
    p * Real.log (r / (p * t)) < p * (r / (p * t) - 1) := by exact mul_log_lt p _ hp (gibbs_arg_pos p r t hp hr ht) (gibbs_ne_one p r t hp ht hne)

private lemma gibbs_term_strict (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) (hne : r ≠ p * t) :
    p * Real.log (r / p) - p * Real.log t < r / t - p := by exact glue_sub_lt _ _ _ _ (gibbs_log p r t hp hr ht) (gibbs_rhs p r t hp ht) (gibbs_core_strict p r t hp hr ht hne)

private lemma one_add_ne (e : ℝ) (he : 0 < e) : 1 + e ≠ 0 := by linarith

private lemma gibbs_balance (p q e : ℝ) (he : 0 < e) :
    ((p + q) / ((1 + e) / e) - p) + ((p + q) / (1 + e) - q) = 0 := by field_simp <;> ring

private lemma one_add_exp_pos (s : ℝ) : 0 < 1 + Real.exp s := by exact by positivity

private lemma one_add_exp_div_pos (s : ℝ) : 0 < (1 + Real.exp s) / Real.exp s := by exact by positivity

private lemma gibbs_first (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p * Real.log ((p + q) / p) - p * Real.log ((1 + Real.exp s) / Real.exp s) ≤
      (p + q) / ((1 + Real.exp s) / Real.exp s) - p := by exact gibbs_term p _ _ hp (by linarith) (by positivity)

private lemma gibbs_second (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) :
    q * Real.log ((p + q) / q) - q * Real.log (1 + Real.exp s) ≤
      (p + q) / (1 + Real.exp s) - q := by exact gibbs_term q _ _ hq (by linarith) (by positivity)

private lemma gibbs_balance_exp (p q s : ℝ) :
    ((p + q) / ((1 + Real.exp s) / Real.exp s) - p) + ((p + q) / (1 + Real.exp s) - q) = 0 := by exact gibbs_balance p q _ (by positivity)

private lemma glue_le (x y A B C D E F : ℝ) (hx : x = A + B) (hy : y = C + D) (h1 : A - C ≤ E)
    (h2 : B - D ≤ F) (h3 : E + F = 0) : x ≤ y := by exact by linarith

private lemma glue_sum_le (a b c e x y : ℝ) (h₁ : a - c ≤ x) (h₂ : b - e ≤ y) (h₃ : x + y = 0) :
    a + b ≤ c + e := by exact by linarith

private lemma gibbs_sum (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p * Real.log ((p + q) / p) + q * Real.log ((p + q) / q) ≤
      p * Real.log ((1 + Real.exp s) / Real.exp s) + q * Real.log (1 + Real.exp s) := by exact glue_sum_le _ _ _ _ _ _ (gibbs_first p q s hp hq) (gibbs_second p q s hp hq) (gibbs_balance_exp p q s)

/-- The log-odds score minimizes the pair risk. -/
theorem ncePairLoss_min (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (s : ℝ) :
    ncePairLoss p q (Real.log (p / q)) ≤ ncePairLoss p q s := by exact glue_sub_le _ _ _ _ (ncePairLoss_opt p q hp hq) (ncePairLoss_eq p q s) (gibbs_sum p q s hp hq)

private lemma eq_log_of_exp (s r : ℝ) (h : Real.exp s = r) : s = Real.log r := by
  subst h
  simpa using Real.log_exp

private lemma exp_ne_odds (p q s : ℝ) (hs : s ≠ Real.log (p / q)) : Real.exp s ≠ p / q := by exact fun h => hs (eq_log_of_exp s _ h)

private lemma odds_cross (p q e : ℝ) (he : 0 < e) (h : p + q = p * ((1 + e) / e)) : e * q = p := by linear_combination e * h + (e * p + p) * mul_inv_cancel₀ (show e ≠ 0 from (he).ne')

private lemma odds_solve (p q e : ℝ) (hq : 0 < q) (he : 0 < e) (h : p + q = p * ((1 + e) / e)) :
    e = p / q := by linear_combination e * q⁻¹ * h - e * mul_inv_cancel₀ (show q ≠ 0 from (hq).ne') + (e * p * q⁻¹ + p * q⁻¹) * mul_inv_cancel₀ (show e ≠ 0 from (he).ne')

private lemma odds_ne (p q s : ℝ) (hq : 0 < q) (hs : Real.exp s ≠ p / q) :
    p + q ≠ p * ((1 + Real.exp s) / Real.exp s) := by
      intro h0
      exact (sub_ne_zero.2 hs) (by linear_combination Real.exp s * q⁻¹ * h0 + (p * Real.exp s * q⁻¹ + p * q⁻¹) * mul_inv_cancel₀ (show Real.exp s ≠ 0 by positivity) - Real.exp s * mul_inv_cancel₀ (show q ≠ 0 from (hq).ne'))

private lemma odds_ne_of_score (p q s : ℝ) (hq : 0 < q) (hs : s ≠ Real.log (p / q)) :
    p + q ≠ p * ((1 + Real.exp s) / Real.exp s) := by exact fun h => hs (eq_log_of_exp s _ (odds_solve p q _ hq (by positivity) h))

private lemma gibbs_strict_abs (p q T : ℝ) (hp : 0 < p) (hq : 0 < q) (hT : 0 < T) (hne : p + q ≠ p * T) :
    p * Real.log ((p + q) / p) - p * Real.log T < (p + q) / T - p := by exact gibbs_term_strict p _ T hp (by linarith) hT hne

private lemma glue_lt (x y A B C D E F : ℝ) (hx : x = A + B) (hy : y = C + D) (h1 : A - C < E)
    (h2 : B - D ≤ F) (h3 : E + F = 0) : x < y := by exact by linarith

private lemma glue_sum_lt (a b c e x y : ℝ) (h₁ : a - c < x) (h₂ : b - e ≤ y) (h₃ : x + y = 0) :
    a + b < c + e := by exact by linarith

private lemma gibbs_sum_abs (p q T S : ℝ) (hp : 0 < p) (hq : 0 < q) (hT : 0 < T) (hne : p + q ≠ p * T)
    (h₂ : q * Real.log ((p + q) / q) - q * Real.log S ≤ (p + q) / S - q)
    (h₃ : ((p + q) / T - p) + ((p + q) / S - q) = 0) :
    p * Real.log ((p + q) / p) + q * Real.log ((p + q) / q) < p * Real.log T + q * Real.log S := by exact glue_sum_lt _ _ _ _ _ _ (gibbs_strict_abs p q T hp hq hT hne) h₂ h₃

private lemma gibbs_first_hne (p q s : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hne : p + q ≠ p * ((1 + Real.exp s) / Real.exp s)) :
    p * Real.log ((p + q) / p) - p * Real.log ((1 + Real.exp s) / Real.exp s) <
      (p + q) / ((1 + Real.exp s) / Real.exp s) - p := by exact gibbs_strict_abs p q _ hp hq (by positivity) hne

private lemma nce_strict_of_sum (p q s : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : p * Real.log ((p + q) / p) + q * Real.log ((p + q) / q) <
      p * Real.log ((1 + Real.exp s) / Real.exp s) + q * Real.log (1 + Real.exp s)) :
    ncePairLoss p q (Real.log (p / q)) < ncePairLoss p q s := by exact glue_sub_lt _ _ _ _ (ncePairLoss_opt p q hp hq) (ncePairLoss_eq p q s) h

private lemma strict_abs (x y p q T S : ℝ) (hp : 0 < p) (hq : 0 < q) (hT : 0 < T) (hne : p + q ≠ p * T)
    (hx : x = p * Real.log ((p + q) / p) + q * Real.log ((p + q) / q))
    (hy : y = p * Real.log T + q * Real.log S)
    (h₂ : q * Real.log ((p + q) / q) - q * Real.log S ≤ (p + q) / S - q)
    (h₃ : ((p + q) / T - p) + ((p + q) / S - q) = 0) : x < y := by
      subst hx
      subst hy
      apply gibbs_sum_abs <;> assumption

private lemma nce_strict_prem (p q s : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hT : 0 < (1 + Real.exp s) / Real.exp s) (hne : p + q ≠ p * ((1 + Real.exp s) / Real.exp s))
    (h₂ : q * Real.log ((p + q) / q) - q * Real.log (1 + Real.exp s) ≤
      (p + q) / (1 + Real.exp s) - q)
    (h₃ : ((p + q) / ((1 + Real.exp s) / Real.exp s) - p) + ((p + q) / (1 + Real.exp s) - q) = 0) :
    ncePairLoss p q (Real.log (p / q)) < ncePairLoss p q s := by exact nce_strict_of_sum p q s hp hq (gibbs_sum_abs p q _ _ hp hq hT hne h₂ h₃)

private lemma nce_strict_hne (p q s : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hne : p + q ≠ p * ((1 + Real.exp s) / Real.exp s)) :
    ncePairLoss p q (Real.log (p / q)) < ncePairLoss p q s := by exact nce_strict_prem p q s hp hq (one_add_exp_div_pos s) hne (gibbs_second p q s hp hq) (gibbs_balance_exp p q s)

private lemma ncePairLoss_strict (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (s : ℝ)
    (hs : s ≠ Real.log (p / q)) :
    ncePairLoss p q (Real.log (p / q)) < ncePairLoss p q s := by exact nce_strict_hne p q s hp hq (odds_ne_of_score p q s hq hs)

private lemma eq_of_strict (x y s t : ℝ) (h : x = y) (g : s ≠ t → y < x) : s = t := by
  subst h
  grind (splits := 4) (ematch := 3)

private lemma eq_min_imp (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (s : ℝ)
    (h : ncePairLoss p q s = ncePairLoss p q (Real.log (p / q))) : s = Real.log (p / q) := by exact eq_of_strict _ _ s _ h (ncePairLoss_strict p q hp hq s)

private lemma eq_min_rev (p q s : ℝ) (h : s = Real.log (p / q)) :
    ncePairLoss p q s = ncePairLoss p q (Real.log (p / q)) := by
      subst h
      exact Eq.refl (ncePairLoss p q (Real.log (p / q)))

/-- **Equality case.** For `0 < p` and `0 < q`, a score `s` attains the value of the loss at the
log-odds score, `ncePairLoss p q s = ncePairLoss p q (Real.log (p / q))`, if and only if
`s = Real.log (p / q)`. By `ncePairLoss_min` that value is the minimum of the loss. -/
theorem ncePairLoss_eq_min_iff (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (s : ℝ) :
    ncePairLoss p q s = ncePairLoss p q (Real.log (p / q)) ↔ s = Real.log (p / q) := by
      constructor
      · intro h
        exact PlatonicRep.MultitaskPMI.eq_min_imp p q hp hq s h
      · intro h
        subst h
        field_simp

/-- PMI score `log (P(z,z') / (k P(z) P(z')))` with `k` negatives per positive. -/
noncomputable def pmiScore {Z : Type*} (k : ℝ) (Ppos : Z → Z → ℝ) (Pmarg : Z → ℝ) (z z' : Z) : ℝ :=
  Real.log (Ppos z z' / (k * Pmarg z * Pmarg z'))

/-- The encoder `f`, read through the observation map `ψ`, attains the minimal contrastive risk
at every pair of world states. -/
def PairOptimal {Z X : Type*} {d : ℕ} (k : ℝ) (Ppos : Z → Z → ℝ) (Pmarg : Z → ℝ) (ψ : Z → X)
    (f : Rep X d) : Prop :=
  ∀ z z' s, ncePairLoss (Ppos z z') (k * Pmarg z * Pmarg z') (repKernel f (ψ z) (ψ z')) ≤
    ncePairLoss (Ppos z z') (k * Pmarg z * Pmarg z') s

private lemma loss_eq_of_optimal (p q s : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : ∀ t, ncePairLoss p q s ≤ ncePairLoss p q t) :
    ncePairLoss p q s = ncePairLoss p q (Real.log (p / q)) := by exact le_antisymm (h _) (ncePairLoss_min p q hp hq s)

private lemma score_eq_of_optimal (p q s : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : ∀ t, ncePairLoss p q s ≤ ncePairLoss p q t) : s = Real.log (p / q) := by exact eq_of_strict _ _ s _ (loss_eq_of_optimal p q s hp hq h) (ncePairLoss_strict p q hp hq s)

private lemma mul_three_pos (k a b : ℝ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) : 0 < k * a * b := by exact by positivity

/-- A pointwise optimal encoder has the PMI kernel. -/
theorem pairOptimal_kernel_eq_pmi {Z X : Type*} {d : ℕ} (k : ℝ) (hk : 0 < k) (Ppos : Z → Z → ℝ)
    (Pmarg : Z → ℝ) (hpos : ∀ z z', 0 < Ppos z z') (hmarg : ∀ z, 0 < Pmarg z) (ψ : Z → X)
    (f : Rep X d) (hf : PairOptimal k Ppos Pmarg ψ f) (z z' : Z) :
    repKernel f (ψ z) (ψ z') = pmiScore k Ppos Pmarg z z' := by exact score_eq_of_optimal _ _ _ (hpos z z') (mul_three_pos k _ _ hk (hmarg z) (hmarg z')) (hf z z')

/-- **Cross-modal PMI convergence.** Optimal text and vision encoders of the same world have the
same kernel on world states, namely the PMI kernel. Feature dimensions may differ. -/
theorem cross_modal_pmi_convergence {Z X Y : Type*} {d e : ℕ} (k : ℝ) (hk : 0 < k)
    (Ppos : Z → Z → ℝ) (Pmarg : Z → ℝ) (hpos : ∀ z z', 0 < Ppos z z') (hmarg : ∀ z, 0 < Pmarg z)
    (ψtext : Z ≃ X) (ψvis : Z ≃ Y) (ftext : Rep X d) (fvis : Rep Y e)
    (htext : PairOptimal k Ppos Pmarg ψtext ftext) (hvis : PairOptimal k Ppos Pmarg ψvis fvis)
    (z z' : Z) :
    repKernel ftext (ψtext z) (ψtext z') = pmiScore k Ppos Pmarg z z' ∧
      repKernel fvis (ψvis z) (ψvis z') = pmiScore k Ppos Pmarg z z' := by exact ⟨pairOptimal_kernel_eq_pmi k hk Ppos Pmarg hpos hmarg _ ftext htext z z', pairOptimal_kernel_eq_pmi k hk Ppos Pmarg hpos hmarg _ fvis hvis z z'⟩

private lemma sum_mul_self_nonneg' {d : ℕ} (v : Fin d → ℝ) : 0 ≤ ∑ i, v i * v i := by exact Finset.sum_nonneg fun i a => mul_self_nonneg _

private lemma dotProduct_self_nonneg' {d : ℕ} (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v := by apply sum_mul_self_nonneg'

private lemma repKernel_self_nonneg {α : Type*} {d : ℕ} (f : Rep α d) (x : α) :
    0 ≤ repKernel f x x := by exact sum_mul_self_nonneg' _

private lemma log_ratio_neg (a b : ℝ) (ha : 0 < a) (hab : a < b) : Real.log (a / b) < 0 := by
  have h_den3 : (0 : ℝ) < b := by (have h_mul0 : (0 : ℝ) < a := (by linear_combination ha); have h_mul1 : (0 : ℝ) < -a + b := (by linear_combination sub_pos.2 hab); have h_id : b - 0 = a + (-a + b) := (by ring); linarith only [h_mul0, h_mul1, h_id])
  have h_den4 : (0 : ℝ) < a := by linear_combination ha
  have h_f5 : (0 : ℝ) < -Real.log (a / b) := by have h_t := Real.log_lt_log (show (0 : ℝ) < a / b by (have h_mul0 : (0 : ℝ) < a * b⁻¹ := (by linear_combination mul_pos ha (inv_pos.2 h_den3)); have h_id : a / b - (0 : ℝ) = a * b⁻¹ := (by ring); linarith only [h_mul0, h_id])) (show a / b < (1 : ℝ) by (have h_mul0 : (0 : ℝ) < (-a + b) * b⁻¹ := (by linear_combination mul_pos (sub_pos.2 hab) (inv_pos.2 h_den3)); have h_id : (1 : ℝ) - a / b = (-a + b) * b⁻¹ := (by linear_combination -mul_inv_cancel₀ (ne_of_gt h_den3)); linarith only [h_mul0, h_id])); rw [Real.log_one] at h_t; linear_combination h_t
  have h_mul0 : (0 : ℝ) < -Real.log (a / b) := by linear_combination h_f5
  have h_id : 0 - Real.log (a / b) = -Real.log (a / b) := by ring
  linarith only [h_mul0, h_id]

private lemma pmiScore_self_neg {Z : Type*} (k : ℝ) (Ppos : Z → Z → ℝ) (Pmarg : Z → ℝ) (z : Z)
    (hpos : 0 < Ppos z z) (hz : Ppos z z < k * Pmarg z * Pmarg z) :
    pmiScore k Ppos Pmarg z z < 0 := by exact log_ratio_neg _ _ hpos hz

private lemma neg_contra (x y : ℝ) (h : x = y) (hx : 0 ≤ x) (hy : y < 0) : False := by linarith

private lemma absurd_of_kernel {Z X : Type*} {d : ℕ} (k : ℝ) (Ppos : Z → Z → ℝ) (Pmarg : Z → ℝ)
    (ψ : Z → X) (z : Z) (hpos : 0 < Ppos z z) (hz : Ppos z z < k * Pmarg z * Pmarg z) (f : Rep X d)
    (h : repKernel f (ψ z) (ψ z) = pmiScore k Ppos Pmarg z z) : False := by exact neg_contra _ _ h (repKernel_self_nonneg f _) (pmiScore_self_neg k Ppos Pmarg z hpos hz)

/-- **Realizability No-Go.** If some state has negative self-PMI, no encoder of any dimension is
pointwise optimal, since a kernel is nonnegative on the diagonal. -/
theorem pairOptimal_unrealizable {Z X : Type*} {d : ℕ} (k : ℝ) (hk : 0 < k) (Ppos : Z → Z → ℝ)
    (Pmarg : Z → ℝ) (hpos : ∀ z z', 0 < Ppos z z') (hmarg : ∀ z, 0 < Pmarg z) (ψ : Z → X)
    (z : Z) (hz : Ppos z z < k * Pmarg z * Pmarg z) (f : Rep X d) :
    ¬ PairOptimal k Ppos Pmarg ψ f := by exact fun h => absurd_of_kernel k Ppos Pmarg ψ z (hpos z z) hz f (pairOptimal_kernel_eq_pmi k hk Ppos Pmarg hpos hmarg ψ f h z z)

/-! ### Bad views: the additive nuisance term -/

/-- Positive-pair law of a modality with independent surface nuisance. -/
def productPos {Z H : Type*} (Pworld : Z → Z → ℝ) (Pnuis : H → H → ℝ) (a b : Z × H) : ℝ :=
  Pworld a.1 b.1 * Pnuis a.2 b.2

/-- Marginal law of a modality with independent surface nuisance. -/
def productMarg {Z H : Type*} (PZ : Z → ℝ) (PH : H → ℝ) (a : Z × H) : ℝ := PZ a.1 * PH a.2

private lemma quotient_split (k P Q a b c e : ℝ) :
    P * Q / (k * (a * c) * (b * e)) = P / (k * a * b) * (Q / (1 * c * e)) := by rw [div_mul_div_comm] <;> first | positivity | ring

private lemma quotient_pos (P k a b : ℝ) (hP : 0 < P) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    0 < P / (k * a * b) := by exact by positivity

private lemma log_mul_of_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log (a * b) = Real.log a + Real.log b := by rw [Real.log_mul] <;> first | positivity | ring

private lemma log_prod_quot (k P Q a b c e : ℝ) (hk : 0 < k) (hP : 0 < P) (hQ : 0 < Q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    Real.log (P / (k * a * b) * (Q / (1 * c * e))) =
      Real.log (P / (k * a * b)) + Real.log (Q / (1 * c * e)) := by exact log_mul_of_pos _ _ (by positivity) (by positivity)

private lemma log_quotient_product (k P Q a b c e : ℝ) (hk : 0 < k) (hP : 0 < P) (hQ : 0 < Q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    Real.log (P * Q / (k * (a * c) * (b * e))) =
      Real.log (P / (k * a * b)) + Real.log (Q / (1 * c * e)) := by exact log_congr _ _ _ (quotient_split k P Q a b c e) (log_prod_quot k P Q a b c e hk hP hQ ha hb hc he)

/-- The PMI score of a product law is world PMI plus nuisance PMI. -/
theorem pmiScore_product {Z H : Type*} (k : ℝ) (hk : 0 < k) (Pworld : Z → Z → ℝ)
    (Pnuis : H → H → ℝ) (PZ : Z → ℝ) (PH : H → ℝ) (hw : ∀ z z', 0 < Pworld z z')
    (hn : ∀ η η', 0 < Pnuis η η') (hZ : ∀ z, 0 < PZ z) (hH : ∀ η, 0 < PH η) (a b : Z × H) :
    pmiScore k (productPos Pworld Pnuis) (productMarg PZ PH) a b =
      pmiScore k Pworld PZ a.1 b.1 + pmiScore 1 Pnuis PH a.2 b.2 := by exact log_quotient_product k _ _ _ _ _ _ hk (hw _ _) (hn _ _) (hZ _) (hZ _) (hH _) (hH _)

private lemma log_zero_imp (x : ℝ) (hx : 0 < x) (h : Real.log x = 0) : x = 1 := by exact Real.eq_one_of_pos_of_log_eq_zero hx h

private lemma log_zero_rev (x : ℝ) (h : x = 1) : Real.log x = 0 := by exact log_congr x _ _ h Real.log_one

private lemma log_zero_iff_of_pos (x : ℝ) (hx : 0 < x) : Real.log x = 0 ↔ x = 1 := by
  constructor
  · apply log_zero_imp <;> assumption
  · intro h
    subst h
    simp only [log_zero_rev]

private lemma ratio_one_imp (P a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : P / (1 * a * b) = 1) : P = a * b := by linear_combination a * b * h - P * mul_inv_cancel₀ (show a ≠ 0 from (ha).ne') - P * a * a⁻¹ * mul_inv_cancel₀ (show b ≠ 0 from (hb).ne')

private lemma ratio_one_rev (P a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : P = a * b) : P / (1 * a * b) = 1 := by linear_combination a⁻¹ * b⁻¹ * h + mul_inv_cancel₀ (show a ≠ 0 from (ha).ne') + a * a⁻¹ * mul_inv_cancel₀ (show b ≠ 0 from (hb).ne')

private lemma ratio_one_iff (P a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    P / (1 * a * b) = 1 ↔ P = a * b := by
      constructor
      · apply ratio_one_imp <;> assumption
      · intro h
        subst h
        field_simp

private lemma quotient_one_pos (P a b : ℝ) (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) : 0 < P / (1 * a * b) := by exact by positivity

private lemma productPos_pos {Z H : Type*} (Pworld : Z → Z → ℝ) (Pnuis : H → H → ℝ)
    (hw : ∀ z z', 0 < Pworld z z') (hn : ∀ η η', 0 < Pnuis η η') (a b : Z × H) :
    0 < productPos Pworld Pnuis a b := by exact mul_pos (hw _ _) (hn _ _)

private lemma productMarg_pos {Z H : Type*} (PZ : Z → ℝ) (PH : H → ℝ) (hZ : ∀ z, 0 < PZ z)
    (hH : ∀ η, 0 < PH η) (a : Z × H) : 0 < productMarg PZ PH a := by exact mul_pos (hZ _) (hH _)

private lemma npz1 {H : Type*} (Pnuis : H → H → ℝ) (PH : H → ℝ)
    (hn : ∀ η η', 0 < Pnuis η η') (hH : ∀ η, 0 < PH η) (η η' : H) :
    pmiScore 1 Pnuis PH η η' = 0 ↔ Pnuis η η' / (1 * PH η * PH η') = 1 := by exact log_zero_iff_of_pos _ (quotient_one_pos _ _ _ (hn η η') (hH η) (hH η'))

private lemma iff_tr (p q r : Prop) (h : p ↔ q) (h' : q ↔ r) : p ↔ r := by
  constructor
  · intro h1
    exact of_eq_true (Eq.trans (Eq.symm (propext h')) (Eq.trans (Eq.symm (propext h)) (eq_true h1)))
  · intro h1
    exact of_eq_true (Eq.trans (propext h) (Eq.trans (propext h') (eq_true h1)))

private lemma nuisance_pmi_zero_iff {H : Type*} (Pnuis : H → H → ℝ) (PH : H → ℝ)
    (hn : ∀ η η', 0 < Pnuis η η') (hH : ∀ η, 0 < PH η) (η η' : H) :
    pmiScore 1 Pnuis PH η η' = 0 ↔ Pnuis η η' = PH η * PH η' := by exact iff_tr _ _ _ (npz1 Pnuis PH hn hH η η') (ratio_one_iff _ _ _ (hH η) (hH η'))

private lemma bvk_id {Z : Type*} {d : ℕ} (k : ℝ) (hk : 0 < k) (Ppos : Z → Z → ℝ)
    (Pmarg : Z → ℝ) (hpos : ∀ z z', 0 < Ppos z z') (hmarg : ∀ z, 0 < Pmarg z)
    (f : Rep Z d) (hf : PairOptimal k Ppos Pmarg id f) (z z' : Z) :
    repKernel f z z' = pmiScore k Ppos Pmarg z z' := by exact score_eq_of_optimal _ _ _ (hpos z z') (mul_three_pos k _ _ hk (hmarg z) (hmarg z')) (hf z z')

private lemma bad_view_kernel_eq {Z H : Type*} {d : ℕ} (k : ℝ) (hk : 0 < k)
    (Pworld : Z → Z → ℝ) (Pnuis : H → H → ℝ) (PZ : Z → ℝ) (PH : H → ℝ)
    (hw : ∀ z z', 0 < Pworld z z') (hn : ∀ η η', 0 < Pnuis η η') (hZ : ∀ z, 0 < PZ z)
    (hH : ∀ η, 0 < PH η) (f : Rep (Z × H) d)
    (hf : PairOptimal k (productPos Pworld Pnuis) (productMarg PZ PH) id f) (a b : Z × H) :
    repKernel f a b = pmiScore k (productPos Pworld Pnuis) (productMarg PZ PH) a b := by exact PlatonicRep.MultitaskPMI.bvk_id k hk _ _ (PlatonicRep.MultitaskPMI.productPos_pos Pworld Pnuis hw hn) (PlatonicRep.MultitaskPMI.productMarg_pos PZ PH hZ hH) f hf a b

private lemma add_eq_self_iff (x a b : ℝ) (P : Prop) (h : x = a + b) (hb : b = 0 ↔ P) : x = a ↔ P := by
  constructor
  · grind (splits := 4) (ematch := 3)
  · simp_all

private lemma rtr {x y z : ℝ} (hx : x = y) (h : y = z) : x = z := by exact by linarith

private lemma bvs {Z H : Type*} (k : ℝ) (hk : 0 < k)
    (Pworld : Z → Z → ℝ) (Pnuis : H → H → ℝ) (PZ : Z → ℝ) (PH : H → ℝ)
    (hw : ∀ z z', 0 < Pworld z z') (hn : ∀ η η', 0 < Pnuis η η') (hZ : ∀ z, 0 < PZ z)
    (hH : ∀ η, 0 < PH η) (a b : Z × H) (x : ℝ)
    (hx : x = pmiScore k (productPos Pworld Pnuis) (productMarg PZ PH) a b) :
    x = pmiScore k Pworld PZ a.1 b.1 + pmiScore 1 Pnuis PH a.2 b.2 := by exact rtr hx (pmiScore_product k hk Pworld Pnuis PZ PH hw hn hZ hH a b)

private lemma bad_view_of_kernel {Z H : Type*} (k : ℝ) (hk : 0 < k)
    (Pworld : Z → Z → ℝ) (Pnuis : H → H → ℝ) (PZ : Z → ℝ) (PH : H → ℝ)
    (hw : ∀ z z', 0 < Pworld z z') (hn : ∀ η η', 0 < Pnuis η η') (hZ : ∀ z, 0 < PZ z)
    (hH : ∀ η, 0 < PH η) (a b : Z × H) (x : ℝ)
    (hx : x = pmiScore k (productPos Pworld Pnuis) (productMarg PZ PH) a b) :
    x = pmiScore k Pworld PZ a.1 b.1 ↔ Pnuis a.2 b.2 = PH a.2 * PH b.2 := by exact add_eq_self_iff x _ _ _ (bvs k hk Pworld Pnuis PZ PH hw hn hZ hH a b x hx) (nuisance_pmi_zero_iff Pnuis PH hn hH _ _)

private lemma bvok {Z H : Type*} {k : ℝ} (hk : 0 < k)
    {Pworld : Z → Z → ℝ} {Pnuis : H → H → ℝ} {PZ : Z → ℝ} {PH : H → ℝ}
    (hw : ∀ z z', 0 < Pworld z z') (hn : ∀ η η', 0 < Pnuis η η') (hZ : ∀ z, 0 < PZ z)
    (hH : ∀ η, 0 < PH η) {a b : Z × H} {x : ℝ}
    (hx : x = pmiScore k (productPos Pworld Pnuis) (productMarg PZ PH) a b) :
    x = pmiScore k Pworld PZ a.1 b.1 ↔ Pnuis a.2 b.2 = PH a.2 * PH b.2 := by exact add_eq_self_iff x _ _ _ (bvs k hk Pworld Pnuis PZ PH hw hn hZ hH a b x hx) (nuisance_pmi_zero_iff Pnuis PH hn hH _ _)

private lemma bvke {Z H : Type*} {d : ℕ} {k : ℝ} (hk : 0 < k)
    {Pworld : Z → Z → ℝ} {Pnuis : H → H → ℝ} {PZ : Z → ℝ} {PH : H → ℝ}
    (hw : ∀ z z', 0 < Pworld z z') (hn : ∀ η η', 0 < Pnuis η η') (hZ : ∀ z, 0 < PZ z)
    (hH : ∀ η, 0 < PH η) {f : Rep (Z × H) d}
    (hf : PairOptimal k (productPos Pworld Pnuis) (productMarg PZ PH) id f) {a b : Z × H} :
    repKernel f a b = pmiScore k (productPos Pworld Pnuis) (productMarg PZ PH) a b := by exact PlatonicRep.MultitaskPMI.bvk_id k hk _ _ (PlatonicRep.MultitaskPMI.productPos_pos Pworld Pnuis hw hn) (PlatonicRep.MultitaskPMI.productMarg_pos PZ PH hZ hH) f hf a b

/-- **Bad-view corruption.** An optimal encoder of the nuisance-carrying modality has the world PMI
kernel at a pair exactly when the nuisance is independent across that pair. -/
theorem bad_view_kernel_eq_world_iff {Z H : Type*} {d : ℕ} (k : ℝ) (hk : 0 < k)
    (Pworld : Z → Z → ℝ) (Pnuis : H → H → ℝ) (PZ : Z → ℝ) (PH : H → ℝ)
    (hw : ∀ z z', 0 < Pworld z z') (hn : ∀ η η', 0 < Pnuis η η') (hZ : ∀ z, 0 < PZ z)
    (hH : ∀ η, 0 < PH η) (f : Rep (Z × H) d)
    (hf : PairOptimal k (productPos Pworld Pnuis) (productMarg PZ PH) id f) (a b : Z × H) :
    repKernel f a b = pmiScore k Pworld PZ a.1 b.1 ↔ Pnuis a.2 b.2 = PH a.2 * PH b.2 := by exact bvok hk hw hn hZ hH (bvke hk hw hn hZ hH hf)

/-! ### No-Go: too few tasks, or no whitening -/

private lemma nogo_wit_id (c : ℝ) : ∀ z : Fin 2 → ℝ, ![c, 0] ⬝ᵥ z = c * z 0 := by simp [dotProduct]

private lemma nogo_wit_proj (c : ℝ) : ∀ z : Fin 2 → ℝ, ![c, 0] ⬝ᵥ ![z 0, 0] = c * z 0 := by simpa using dotProduct

private lemma nogo_solves_id (c : ℝ) :
    Solves (fun z : Fin 2 → ℝ => z) (fun z => c * z 0) := by
      (
        unfold Solves
        exact ⟨_, fun x => nogo_wit_id c _⟩
      )

private lemma nogo_solves_proj (c : ℝ) :
    Solves (fun z : Fin 2 → ℝ => ![z 0, 0]) (fun z => c * z 0) := by
      (
        unfold Solves
        exact ⟨_, nogo_wit_proj c⟩
      )

private lemma nogo_kernel_id : repKernel (fun z : Fin 2 → ℝ => z) ![0, 1] ![0, 1] = 1 := by simp [repKernel]

private lemma nogo_kernel_proj :
    repKernel (fun z : Fin 2 → ℝ => ![z 0, 0]) ![0, 1] ![0, 1] = 0 := by simp [PlatonicRep.MultitaskPMI.repKernel]

private lemma ne_of_values {β : Type*} (K L : β → β → ℝ) (x y : β) (a b : ℝ) (hK : K x y = a)
    (hL : L x y = b) (hab : a ≠ b) : K ≠ L := by
      intro h
      subst hK
      subst hL
      subst h
      exact hab (Eq.refl (K x y))

private lemma nogo_kernel_ne : repKernel (fun z : Fin 2 → ℝ => z) ≠
    repKernel (fun z : Fin 2 → ℝ => ![z 0, 0]) := by
      (
        have fact1 : repKernel (fun z => z) ![0, 1] ![0, 1] = 1 := by apply nogo_kernel_id <;> first | assumption | solve_by_elim (maxDepth := 3) | linarith | positivity | omega | (norm_num; done) | fun_prop | (intros; positivity) | (norm_cast; exact le_top) | (first | apply pow_pos | apply pow_le_one₀ | apply one_le_pow₀) <;> linarith | skip
        have fact2 : repKernel (fun z => ![z 0, 0]) ![0, 1] ![0, 1] = 0 := by apply nogo_kernel_proj <;> first | assumption | solve_by_elim (maxDepth := 3) | linarith | positivity | omega | (norm_num; done) | fun_prop | (intros; positivity) | (norm_cast; exact le_top) | (first | apply pow_pos | apply pow_le_one₀ | apply one_le_pow₀) <;> linarith | skip
      )
      aesop (add safe ne_of_values)

private lemma mulVec_zero_cancel (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsUnit A.det) (v : Fin 2 → ℝ)
    (h : A *ᵥ v = 0) : v = 0 := by exact eq_zero_of_mulVec_eq_zero (IsUnit.ne_zero hA) h

private lemma nogo_vec_ne : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by norm_num at *

private lemma im_glue (x y : Fin 2 → ℝ) (h : x = y) (h0 : x = 0) : y = 0 := by exact Eq.trans (Eq.symm h) h0

private lemma nogo_vz : (![(![0, 1] : Fin 2 → ℝ) 0, 0] : Fin 2 → ℝ) = 0 := by
  funext i
  fin_cases i <;> rfl

private lemma nogo_image (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ z : Fin 2 → ℝ, ![z 0, 0] = A *ᵥ z) : A *ᵥ ![0, 1] = 0 := by exact im_glue _ _ (h _) nogo_vz

private lemma nmz {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsUnit A.det)
    (h : ∀ z : Fin 2 → ℝ, ![z 0, 0] = A *ᵥ z) : (![0, 1] : Fin 2 → ℝ) = 0 := by exact mulVec_zero_cancel A hA _ (nogo_image A h)

private lemma nogo_no_map_aux (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsUnit A.det)
    (h : ∀ z : Fin 2 → ℝ, ![z 0, 0] = A *ᵥ z) : False := by exact nogo_vec_ne (nmz hA h)

private lemma nogo_no_map : ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsUnit A.det ∧
    ∀ z : Fin 2 → ℝ, ![z 0, 0] = A *ᵥ z := by simpa using nogo_no_map_aux

private lemma nogo_solves_both : ∀ c : ℝ, Solves (fun z : Fin 2 → ℝ => z) (fun z => c * z 0) ∧
    Solves (fun z : Fin 2 → ℝ => ![z 0, 0]) (fun z => c * z 0) := by
      (
        intro c
        exact ⟨nogo_solves_id c, nogo_solves_proj c⟩
      )

private lemma nogo_pack (f g : Rep (Fin 2 → ℝ) 2)
    (h₁ : ∀ c : ℝ, Solves f (fun z => c * z 0) ∧ Solves g (fun z => c * z 0))
    (h₂ : repKernel f ≠ repKernel g)
    (h₃ : ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsUnit A.det ∧ ∀ z, g z = A *ᵥ f z) :
    ∃ f g : Rep (Fin 2 → ℝ) 2,
      (∀ c : ℝ, Solves f (fun z => c * z 0) ∧ Solves g (fun z => c * z 0)) ∧
      repKernel f ≠ repKernel g ∧
      ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsUnit A.det ∧ ∀ z, g z = A *ᵥ f z := by exact ⟨f, g, h₁, h₂, h₃⟩

/-- **Task-rank disunion.** If all tasks read only the first world coordinate, two representations
solve every task exactly, have different kernels, and no invertible map relates them. -/
theorem task_rank_disunion_nogo :
    ∃ f g : Rep (Fin 2 → ℝ) 2,
      (∀ c : ℝ, Solves f (fun z => c * z 0) ∧ Solves g (fun z => c * z 0)) ∧
      repKernel f ≠ repKernel g ∧
      ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsUnit A.det ∧ ∀ z, g z = A *ᵥ f z := by exact ⟨_, _, fun c => ⟨(nogo_solves_both c).1, (nogo_solves_both c).2⟩, nogo_kernel_ne, nogo_no_map⟩

private lemma scale_det : IsUnit ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by simpa using det_smul

private lemma scale_mulVec (z : Fin 2 → ℝ) :
    (2 : ℝ) • z = ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ z := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]

private lemma scale_kernel :
    repKernel (fun z : Fin 2 → ℝ => (2 : ℝ) • z) ![0, 1] ![0, 1] = 4 := by
      simp only [repKernel]
      norm_num

private lemma one_ne_four : (1 : ℝ) ≠ 4 := by norm_num at *

private lemma scale_kernel_ne : repKernel (fun z : Fin 2 → ℝ => z) ≠
    repKernel (fun z : Fin 2 → ℝ => (2 : ℝ) • z) := by exact ne_of_values _ _ _ _ _ _ nogo_kernel_id scale_kernel one_ne_four

private lemma scale_pack (f g : Rep (Fin 2 → ℝ) 2) (A : Matrix (Fin 2) (Fin 2) ℝ) (h₁ : IsUnit A.det)
    (h₂ : ∀ z, g z = A *ᵥ f z) (h₃ : repKernel f ≠ repKernel g) :
    ∃ (f g : Rep (Fin 2 → ℝ) 2) (A : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit A.det ∧ (∀ z, g z = A *ᵥ f z) ∧ repKernel f ≠ repKernel g := by exact ⟨f, g, A, h₁, h₂, h₃⟩

/-- **Whitening is necessary.** An invertible linear relation alone does not give equal kernels. -/
theorem linear_equivalence_without_whitening_nogo :
    ∃ (f g : Rep (Fin 2 → ℝ) 2) (A : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit A.det ∧ (∀ z, g z = A *ᵥ f z) ∧ repKernel f ≠ repKernel g := by exact ⟨_, _, _, scale_det, scale_mulVec, scale_kernel_ne⟩

end PlatonicRep.MultitaskPMI
