-- SPDX-License-Identifier: MIT
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Zero-shot and quantitative transfer of linear adapters

A linear adapter is fitted on anchor inputs and evaluated on all inputs. The module covers exact
transfer with spanning anchors, an error bound under approximate alignment, orthogonal Procrustes,
and the failure of transfer when the anchors do not span the feature space.
-/

open Matrix

namespace PlatonicRep.AdapterTransfer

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

/-- Euclidean norm of a coordinate vector. -/
noncomputable def l2norm {d : ℕ} (v : Fin d → ℝ) : ℝ := √(v ⬝ᵥ v)

/-- An affine readout skill. -/
def skill {d : ℕ} (w : Fin d → ℝ) (b : ℝ) (u : Fin d → ℝ) : ℝ := w ⬝ᵥ u + b

/-! ### Exact zero-shot transfer -/

private lemma mulVec_apply_comm {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (j : Fin d) :
    (W *ᵥ v) j = ∑ k, v k * W j k := by simp only [mulVec, dotProduct, mul_comm]

private lemma featureMatrix_mul_transpose_apply {α : Type*} {d : ℕ} (f : Rep α d) (a : Fin d → α)
    (W : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (featureMatrix f a * Wᵀ) i j = (W *ᵥ f (a i)) j := by apply mulVec_apply_comm

private lemma eq_of_eq_eq {β : Type*} (x y z : β) (e : y = z) (h : z = x) : x = y := by exact Eq.trans (Eq.symm h) (Eq.symm e)

private lemma featureMatrix_adapter_value {α : Type*} {d : ℕ} (f g : Rep α d) (a : Fin d → α)
    (W : Matrix (Fin d) (Fin d) ℝ) (hW : ∀ i, W *ᵥ f (a i) = g (a i)) (i j : Fin d) :
    (W *ᵥ f (a i)) j = featureMatrix g a i j := by aesop (add safe featureMatrix)

private lemma featureMatrix_adapter_apply {α : Type*} {d : ℕ} (f g : Rep α d) (a : Fin d → α)
    (W : Matrix (Fin d) (Fin d) ℝ) (hW : ∀ i, W *ᵥ f (a i) = g (a i)) (i j : Fin d) :
    featureMatrix g a i j = (featureMatrix f a * Wᵀ) i j := by exact eq_of_eq_eq _ _ _ (featureMatrix_mul_transpose_apply f a W i j) (featureMatrix_adapter_value f g a W hW i j)

private lemma featureMatrix_adapter {α : Type*} {d : ℕ} {f g : Rep α d} {a : Fin d → α}
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : ∀ i, W *ᵥ f (a i) = g (a i)) :
    featureMatrix g a = featureMatrix f a * Wᵀ := by exact ext (featureMatrix_adapter_apply f g a W hW)

private lemma featureMatrix_gram_eq {α : Type*} {d : ℕ} {f g : Rep α d}
    (h : ∀ x y, repKernel f x y = repKernel g x y) {a : Fin d → α} :
    featureMatrix f a * (featureMatrix f a)ᵀ = featureMatrix g a * (featureMatrix g a)ᵀ := by
  ext i j
  tauto

private lemma mul_left_cancel_of_det {d : ℕ} (F A B : Matrix (Fin d) (Fin d) ℝ) (hF : IsUnit F.det)
    (h : F * A = F * B) : A = B := by exact IsUnit.mul_left_cancel ((isUnit_iff_isUnit_det F).2 hF) h

private lemma mul_right_cancel_of_det {d : ℕ} (F A B : Matrix (Fin d) (Fin d) ℝ) (hF : IsUnit F.det)
    (h : A * F = B * F) : A = B := by exact IsUnit.mul_right_cancel ((isUnit_iff_isUnit_det F).2 hF) h

private lemma isUnit_det_transpose' {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (hF : IsUnit F.det) :
    IsUnit (Fᵀ).det := by aesop (add safe Matrix.det_transpose)

private lemma cancel_gram_right {d : ℕ} (F M : Matrix (Fin d) (Fin d) ℝ) (hF : IsUnit F.det)
    (h : F * Fᵀ = F * M * Fᵀ) : F = F * M := by exact mul_right_cancel_of_det _ F _ (isUnit_det_transpose' F hF) h

private lemma mul_one_glue {d : ℕ} (F X : Matrix (Fin d) (Fin d) ℝ) (h : F = X) : X = F * 1 := by exact eq_of_eq_eq X _ F (Matrix.mul_one F) h

private lemma cancel_gram_mul_one {d : ℕ} (F M : Matrix (Fin d) (Fin d) ℝ) (hF : IsUnit F.det)
    (h : F * Fᵀ = F * M * Fᵀ) : F * M = F * 1 := by exact mul_one_glue F _ (cancel_gram_right F M hF h)

private lemma cancel_gram {d : ℕ} {F M : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F.det)
    (h : F * Fᵀ = F * M * Fᵀ) : M = 1 := by exact mul_left_cancel_of_det F M _ hF (cancel_gram_mul_one F M hF h)

private lemma mul_transpose_gram {d : ℕ} (F W : Matrix (Fin d) (Fin d) ℝ) :
    F * Wᵀ * (F * Wᵀ)ᵀ = F * (Wᵀ * W) * Fᵀ := by simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

private lemma gram_glue {d : ℕ} {A B G X : Matrix (Fin d) (Fin d) ℝ} (h : A = G * Gᵀ) (hG : G = X)
    (e : X * Xᵀ = B) : A = B := by exact Eq.trans (Eq.trans (Eq.trans h (congrArg (fun x => G * x) (congrArg (fun x => xᵀ) hG))) (congrArg (fun x => x * Xᵀ) hG)) e

private lemma mul_transpose_gram_i {d : ℕ} {F W : Matrix (Fin d) (Fin d) ℝ} :
    F * Wᵀ * (F * Wᵀ)ᵀ = F * (Wᵀ * W) * Fᵀ := by simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

private lemma gram_of_adapter {d : ℕ} {F G W : Matrix (Fin d) (Fin d) ℝ} (h : F * Fᵀ = G * Gᵀ)
    (hG : G = F * Wᵀ) : F * Fᵀ = F * (Wᵀ * W) * Fᵀ := by exact gram_glue h hG (mul_transpose_gram F W)

private lemma anchor_gram_of_eq {α : Type*} {d : ℕ} {f g : Rep α d}
    (h : ∀ x y, repKernel f x y = repKernel g x y) {a : Fin d → α}
    {W : Matrix (Fin d) (Fin d) ℝ} (hG : featureMatrix g a = featureMatrix f a * Wᵀ) :
    featureMatrix f a * (featureMatrix f a)ᵀ = featureMatrix f a * (Wᵀ * W) * (featureMatrix f a)ᵀ := by exact gram_of_adapter (featureMatrix_gram_eq h) hG

private lemma anchor_adapter_gram {α : Type*} {d : ℕ} {f g : Rep α d}
    (h : ∀ x y, repKernel f x y = repKernel g x y) {a : Fin d → α}
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : ∀ i, W *ᵥ f (a i) = g (a i)) :
    featureMatrix f a * (featureMatrix f a)ᵀ =
      featureMatrix f a * (Wᵀ * W) * (featureMatrix f a)ᵀ := by exact anchor_gram_of_eq h (featureMatrix_adapter hW)

private lemma anchor_adapter_transpose_mul {α : Type*} {d : ℕ} {f g : Rep α d}
    (h : ∀ x y, repKernel f x y = repKernel g x y) {a : Fin d → α}
    (hF : IsUnit (featureMatrix f a).det) {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : ∀ i, W *ᵥ f (a i) = g (a i)) : Wᵀ * W = 1 := by exact cancel_gram hF (anchor_adapter_gram h hW)

private lemma mul_transpose_of_transpose_mul {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} (h : Wᵀ * W = 1) :
    W * Wᵀ = 1 := by exact mul_eq_one_comm.1 h

private lemma isOrthogonal_mk {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} (h : Wᵀ * W = 1) (h' : W * Wᵀ = 1) :
    IsOrthogonal W := by
      (
        unfold IsOrthogonal
        exact ⟨h, h'⟩
      )

private lemma isOrthogonal_of_transpose_mul {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} (h : Wᵀ * W = 1) :
    IsOrthogonal W := by exact isOrthogonal_mk h (mul_transpose_of_transpose_mul h)

/-- An adapter fitted on `d` spanning anchors of an aligned pair is orthogonal. -/
theorem anchor_adapter_isOrthogonal {α : Type*} {d : ℕ} (f g : Rep α d)
    (h : ∀ x y, repKernel f x y = repKernel g x y) (a : Fin d → α)
    (hF : IsUnit (featureMatrix f a).det) (W : Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ i, W *ᵥ f (a i) = g (a i)) : IsOrthogonal W := by exact isOrthogonal_of_transpose_mul (anchor_adapter_transpose_mul h hF hW)

private lemma featureMatrix_mulVec_eq {α : Type*} {d : ℕ} {f g : Rep α d}
    (h : ∀ x y, repKernel f x y = repKernel g x y) {a : Fin d → α} {x : α} :
    featureMatrix f a *ᵥ f x = featureMatrix g a *ᵥ g x := by
      funext x1
      tauto

private lemma mulVec_injective_of_det {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : IsUnit G.det) :
    Function.Injective G.mulVec := by exact mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det G).2 hG)

private lemma mulVec_cancel {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : IsUnit G.det)
    {u v : Fin d → ℝ} (h : G *ᵥ u = G *ᵥ v) : u = v := by exact mulVec_injective_of_det ‹_› ‹_›

private lemma isUnit_det_of_transpose_mul {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} (h : Wᵀ * W = 1) :
    IsUnit (Wᵀ).det := by exact isUnit_det_of_right_inverse h

private lemma isUnit_det_mul {d : ℕ} {F K : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F.det)
    (hK : IsUnit K.det) : IsUnit (F * K).det := by aesop (add safe Matrix.det_mul)

private lemma isUnit_det_congr {d : ℕ} {G X : Matrix (Fin d) (Fin d) ℝ} (hG : G = X) (h : IsUnit X.det) : IsUnit G.det := by
  subst hG
  assumption

private lemma isUnit_det_mul_transpose {d : ℕ} {F W : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F.det)
    (hO : Wᵀ * W = 1) : IsUnit (F * Wᵀ).det := by exact isUnit_det_mul hF (isUnit_det_of_transpose_mul hO)

private lemma isUnit_det_of_adapter {d : ℕ} {F G W : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnit F.det)
    (hG : G = F * Wᵀ) (hO : Wᵀ * W = 1) : IsUnit G.det := by exact isUnit_det_congr hG (isUnit_det_mul_transpose hF hO)

private lemma featureMatrix_target_isUnit {α : Type*} {d : ℕ} {f g : Rep α d} {a : Fin d → α}
    (hF : IsUnit (featureMatrix f a).det) {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : ∀ i, W *ᵥ f (a i) = g (a i)) (hO : Wᵀ * W = 1) :
    IsUnit (featureMatrix g a).det := by exact isUnit_det_of_adapter hF (featureMatrix_adapter hW) hO

private lemma mul_assoc_three {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ} : A * B * C = A * (B * C) := by exact Matrix.mul_assoc A B C

private lemma mul_eq_one_glue {d : ℕ} {F M X : Matrix (Fin d) (Fin d) ℝ} (e : X = F * M) (hM : M = 1) : X = F := by
  ext i j
  simp_all

private lemma mul_transpose_mul_cancel {d : ℕ} {F W : Matrix (Fin d) (Fin d) ℝ} (hO : Wᵀ * W = 1) :
    F * Wᵀ * W = F := by exact mul_eq_one_glue mul_assoc_three hO

private lemma mul_congr_glue {d : ℕ} {F G W X : Matrix (Fin d) (Fin d) ℝ} (hG : G = X) (e : X * W = F) :
    G * W = F := by exact Eq.trans (congrArg (fun x => x * W) hG) e

private lemma adapter_mul_eq {d : ℕ} {F G W : Matrix (Fin d) (Fin d) ℝ} (hG : G = F * Wᵀ)
    (hO : Wᵀ * W = 1) : G * W = F := by exact mul_congr_glue hG (mul_transpose_mul_cancel hO)

private lemma mulVec_mulVec_of_mul_eq {d : ℕ} {F G W : Matrix (Fin d) (Fin d) ℝ} (h : G * W = F)
    {v : Fin d → ℝ} : G *ᵥ (W *ᵥ v) = F *ᵥ v := by
      funext x
      simp [h]

private lemma adapter_mulVec {d : ℕ} {F G W : Matrix (Fin d) (Fin d) ℝ} (hG : G = F * Wᵀ)
    (hO : Wᵀ * W = 1) {v : Fin d → ℝ} : G *ᵥ (W *ᵥ v) = F *ᵥ v := by exact mulVec_mulVec_of_mul_eq (adapter_mul_eq hG hO)

private lemma featureMatrix_target_mulVec {α : Type*} {d : ℕ} {f g : Rep α d} {a : Fin d → α}
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : ∀ i, W *ᵥ f (a i) = g (a i)) (hO : Wᵀ * W = 1)
    {v : Fin d → ℝ} : featureMatrix g a *ᵥ (W *ᵥ v) = featureMatrix f a *ᵥ v := by exact adapter_mulVec (featureMatrix_adapter hW) hO

private lemma zero_shot_mulVec_step {α : Type*} {d : ℕ} {f g : Rep α d} {a : Fin d → α}
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : ∀ i, W *ᵥ f (a i) = g (a i)) (hO : Wᵀ * W = 1) {x : α}
    (e : featureMatrix f a *ᵥ f x = featureMatrix g a *ᵥ g x) : featureMatrix g a *ᵥ (W *ᵥ f x) = featureMatrix g a *ᵥ g x := by exact Eq.trans (featureMatrix_target_mulVec hW hO) e

private lemma zero_shot_mulVec {α : Type*} {d : ℕ} {f g : Rep α d}
    (h : ∀ x y, repKernel f x y = repKernel g x y) {a : Fin d → α}
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : ∀ i, W *ᵥ f (a i) = g (a i)) (hO : Wᵀ * W = 1) {x : α} :
    featureMatrix g a *ᵥ (W *ᵥ f x) = featureMatrix g a *ᵥ g x := by exact zero_shot_mulVec_step hW hO (featureMatrix_mulVec_eq h)

private lemma zero_shot_step {α : Type*} {d : ℕ} {f g : Rep α d}
    (h : ∀ x y, repKernel f x y = repKernel g x y) {a : Fin d → α}
    (hG : IsUnit (featureMatrix g a).det) {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : ∀ i, W *ᵥ f (a i) = g (a i)) (hO : Wᵀ * W = 1) {x : α} : W *ᵥ f x = g x := by exact mulVec_cancel hG (zero_shot_mulVec h hW hO)

private lemma zero_shot_of_orthogonal {α : Type*} {d : ℕ} {f g : Rep α d}
    (h : ∀ x y, repKernel f x y = repKernel g x y) {a : Fin d → α}
    (hF : IsUnit (featureMatrix f a).det) {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : ∀ i, W *ᵥ f (a i) = g (a i)) (hO : Wᵀ * W = 1) {x : α} : W *ᵥ f x = g x := by exact zero_shot_step h (featureMatrix_target_isUnit hF hW hO) hW hO

/-- **Zero-shot transfer.** The anchor fit is exact on every input, seen or unseen. -/
theorem zero_shot_transfer {α : Type*} {d : ℕ} (f g : Rep α d)
    (h : ∀ x y, repKernel f x y = repKernel g x y) (a : Fin d → α)
    (hF : IsUnit (featureMatrix f a).det) (W : Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ i, W *ᵥ f (a i) = g (a i)) (x : α) : W *ᵥ f x = g x := by exact zero_shot_of_orthogonal h hF hW (anchor_adapter_transpose_mul h hF hW)

private lemma transpose_mulVec_dotProduct {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (w u : Fin d → ℝ) :
    (Wᵀ *ᵥ w) ⬝ᵥ u = w ⬝ᵥ (W *ᵥ u) := by rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma skill_pull {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} {w u v : Fin d → ℝ} {b : ℝ}
    (h : W *ᵥ u = v) : skill (Wᵀ *ᵥ w) b u = skill w b v := by
      subst h
      simp only [skill, transpose_mulVec_dotProduct]

private lemma zero_shot_transfer_i {α : Type*} {d : ℕ} {f g : Rep α d}
    (h : ∀ x y, repKernel f x y = repKernel g x y) {a : Fin d → α}
    (hF : IsUnit (featureMatrix f a).det) {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : ∀ i, W *ᵥ f (a i) = g (a i)) {x : α} : W *ᵥ f x = g x := by exact zero_shot_of_orthogonal h hF hW (anchor_adapter_transpose_mul h hF hW)

/-- **Skill transplant.** A head trained on `g` runs on `f` after pulling its weights back. -/
theorem skill_transplant {α : Type*} {d : ℕ} (f g : Rep α d)
    (h : ∀ x y, repKernel f x y = repKernel g x y) (a : Fin d → α)
    (hF : IsUnit (featureMatrix f a).det) (W : Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ i, W *ᵥ f (a i) = g (a i)) (w : Fin d → ℝ) (b : ℝ) (x : α) :
    skill (Wᵀ *ᵥ w) b (f x) = skill w b (g x) := by exact skill_pull (zero_shot_transfer_i h hF hW)

/-! ### Quantitative transfer under approximate alignment -/

private lemma l2norm_eq_norm {d : ℕ} (v : Fin d → ℝ) :
    l2norm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by rw [norm_eq_sqrt_real_inner] <;> first | assumption | solve_by_elim (maxDepth := 3) | linarith | positivity | omega | (norm_num; done) | fun_prop | (intros; positivity) | (norm_cast; exact le_top) | (first | apply pow_pos | apply pow_le_one₀ | apply one_le_pow₀) <;> linarith | skip

private lemma l2norm_add_le {d : ℕ} (u v : Fin d → ℝ) : l2norm (u + v) ≤ l2norm u + l2norm v := by simp only [l2norm_eq_norm, WithLp.toLp_add, norm_add_le]

private lemma l2norm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) : l2norm (c • v) = |c| * l2norm v := by simp only [l2norm_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

private lemma l2norm_neg {d : ℕ} (v : Fin d → ℝ) : l2norm (-v) = l2norm v := by simp only [PlatonicRep.AdapterTransfer.l2norm_eq_norm, WithLp.toLp_neg, _root_.norm_neg]

private lemma toLp_sum_fin {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    (WithLp.toLp 2 (∑ i, v i) : EuclideanSpace ℝ (Fin d)) = ∑ i, WithLp.toLp 2 (v i) := by exact WithLp.toLp_sum _ _ _ v

private lemma l2norm_sum_le {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    l2norm (∑ i, v i) ≤ ∑ i, l2norm (v i) := by simp only [l2norm_eq_norm, toLp_sum_fin, norm_sum_le]

private lemma l2norm_le_of_eq_add {d : ℕ} (x y z : Fin d → ℝ) (h : x = y + z) :
    l2norm x ≤ l2norm y + l2norm z := by
      subst h
      apply l2norm_add_le

private lemma l2norm_sub_triangle {d : ℕ} (u v w : Fin d → ℝ) :
    l2norm (u - w) ≤ l2norm (u - v) + l2norm (v - w) := by simp only [l2norm_le_of_eq_add, sub_add_sub_cancel]

private lemma l2norm_sub_le_of_mid {d : ℕ} (u v w : Fin d → ℝ) (ε δ : ℝ) (h₁ : l2norm (u - v) ≤ δ)
    (h₂ : l2norm (v - w) ≤ ε) : l2norm (u - w) ≤ δ + ε := by exact le_trans (l2norm_sub_triangle u v w) (add_le_add h₁ h₂)

private lemma l2norm_eq_of_neg {d : ℕ} (x y : Fin d → ℝ) (h : x = -y) : l2norm x = l2norm y := by
  subst h
  apply l2norm_neg

private lemma sub_eq_neg_sub_fin {d : ℕ} (u v : Fin d → ℝ) : u - v = -(v - u) := by
  funext x
  simp

private lemma l2norm_sub_comm {d : ℕ} (u v : Fin d → ℝ) : l2norm (u - v) = l2norm (v - u) := by exact l2norm_eq_of_neg _ _ (sub_eq_neg_sub_fin u v)

private lemma mulVec_sum_fin {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin m → Fin d → ℝ) :
    A *ᵥ (∑ i, v i) = ∑ i, A *ᵥ v i := by exact mulVec_sum A _ v

private lemma mulVec_smul_sum {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : Fin m → ℝ)
    (u : Fin m → Fin d → ℝ) : ∑ i, A *ᵥ (c i • u i) = ∑ i, c i • (A *ᵥ u i) := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]

private lemma mulVec_combination {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : Fin m → ℝ)
    (u : Fin m → Fin d → ℝ) : A *ᵥ (∑ i, c i • u i) = ∑ i, c i • (A *ᵥ u i) := by exact Eq.trans (mulVec_sum_fin A _) (mulVec_smul_sum A c u)

private lemma sub_glue {d : ℕ} {x y x' y' z : Fin d → ℝ} (h : x = x') (k : y = y')
    (e : x' - y' = z) : x - y = z := by exact Eq.trans (Eq.trans (congrArg (fun x => x - y) h) (congrArg (fun x => x' - x) (Eq.symm (Eq.symm k)))) e

private lemma sum_smul_sub {d m : ℕ} (c : Fin m → ℝ) (u v : Fin m → Fin d → ℝ) :
    ∑ i, c i • u i - ∑ i, c i • v i = ∑ i, c i • (u i - v i) := by simp only [smul_sub, Finset.sum_sub_distrib]

private lemma combination_sub {d m : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {c : Fin m → ℝ}
    {u : Fin m → Fin d → ℝ} : A *ᵥ (∑ i, c i • u i) - B *ᵥ (∑ i, c i • u i) =
      ∑ i, c i • (A *ᵥ u i - B *ᵥ u i) := by simp only [mulVec_combination, smul_sub, Finset.sum_sub_distrib]

private lemma abs_mul_le_mul_abs (c r t : ℝ) (h : t ≤ r) : |c| * t ≤ r * |c| := by
  have key0 : |c| * t ≤ |c| * r := le_of_eq_of_le (by ring1) (le_of_le_of_eq (mul_le_mul_of_nonneg_left h (show 0 ≤ |c| by positivity)) (by ring1))
  have goal' : |c| * t ≤ |c| * r := by linarith only [key0]
  exact le_of_eq_of_le (by ring1) (le_of_le_of_eq goal' (by ring1))

private lemma abs_glue (x c r t : ℝ) (e : x = |c| * t) (h : t ≤ r) : x ≤ r * |c| := by
  (
    have h1 := abs_mul_le_mul_abs c r t h
    linarith
  )

private lemma l2norm_smul_le {d : ℕ} {c r : ℝ} {v : Fin d → ℝ} (h : l2norm v ≤ r) :
    l2norm (c • v) ≤ r * |c| := by exact abs_glue _ c r _ (l2norm_smul c v) h

private lemma sum_le_mul_sum {m : ℕ} {x y : Fin m → ℝ} {r : ℝ} (h : ∀ i, x i ≤ r * y i) :
    ∑ i, x i ≤ r * ∑ i, y i := by
      have key : (0 : ℝ) ≤ ∑ i : Fin m, (r * y i + -1 * x i) := Finset.sum_nonneg fun i _ => by have p := h i; linarith
      have key_sum : ∑ i : Fin m, (r * y i + -1 * x i) = r * ∑ i : Fin m, y i + -1 * ∑ i : Fin m, x i := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)
      linear_combination key + key_sum

private lemma l2norm_smul_le_all {d m : ℕ} {c : Fin m → ℝ} {v : Fin m → Fin d → ℝ} {r : ℝ}
    (h : ∀ i, l2norm (v i) ≤ r) : ∀ i, l2norm (c i • v i) ≤ r * |c i| := by
      (
        intro i
        exact l2norm_smul_le (h i)
      )

private lemma sum_l2norm_smul_le {d m : ℕ} {c : Fin m → ℝ} {v : Fin m → Fin d → ℝ} {r : ℝ}
    (h : ∀ i, l2norm (v i) ≤ r) : ∑ i, l2norm (c i • v i) ≤ r * ∑ i, |c i| := by exact sum_le_mul_sum (l2norm_smul_le_all h)

private lemma l2norm_sum_le_of_le {d m : ℕ} {v : Fin m → Fin d → ℝ} {r : ℝ}
    (h : ∑ i, l2norm (v i) ≤ r) : l2norm (∑ i, v i) ≤ r := by exact le_trans (l2norm_sum_le v) h

private lemma l2norm_combination_step {d m : ℕ} {c : Fin m → ℝ} {v : Fin m → Fin d → ℝ} {r : ℝ}
    (h : ∑ i, l2norm (c i • v i) ≤ r) : l2norm (∑ i, c i • v i) ≤ r := by exact l2norm_sum_le_of_le h

private lemma l2norm_combination_le {d m : ℕ} {c : Fin m → ℝ} {v : Fin m → Fin d → ℝ} {r : ℝ}
    (h : ∀ i, l2norm (v i) ≤ r) : l2norm (∑ i, c i • v i) ≤ r * ∑ i, |c i| := by exact l2norm_combination_step (sum_l2norm_smul_le h)

private lemma l2norm_le_congr {d : ℕ} {x y : Fin d → ℝ} {r : ℝ} (e : x = y) (h : l2norm y ≤ r) :
    l2norm x ≤ r := by exact le_of_eq_of_le (congrArg (fun x => l2norm x) e) h

private lemma combination_error_step {d m : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {c : Fin m → ℝ}
    {u : Fin m → Fin d → ℝ} {r : ℝ} (h : l2norm (∑ i, c i • (A *ᵥ u i - B *ᵥ u i)) ≤ r) :
    l2norm (A *ᵥ (∑ i, c i • u i) - B *ᵥ (∑ i, c i • u i)) ≤ r := by exact l2norm_le_congr combination_sub h

private lemma combination_error_mid {d m : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {c : Fin m → ℝ}
    {u : Fin m → Fin d → ℝ} {r : ℝ} (h : ∀ i, l2norm (A *ᵥ u i - B *ᵥ u i) ≤ r) :
    l2norm (∑ i, c i • (A *ᵥ u i - B *ᵥ u i)) ≤ r * ∑ i, |c i| := by exact l2norm_combination_le h

private lemma ce2 {d m : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {c : Fin m → ℝ}
    {u : Fin m → Fin d → ℝ} {r : ℝ}
    (h : l2norm (∑ i, c i • (A *ᵥ u i - B *ᵥ u i)) ≤ r * ∑ i, |c i|) :
    l2norm (A *ᵥ (∑ i, c i • u i) - B *ᵥ (∑ i, c i • u i)) ≤ r * ∑ i, |c i| := by exact combination_error_step h

private lemma combination_error {d m : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {c : Fin m → ℝ}
    {u : Fin m → Fin d → ℝ} {r : ℝ} (h : ∀ i, l2norm (A *ᵥ u i - B *ᵥ u i) ≤ r) :
    l2norm (A *ᵥ (∑ i, c i • u i) - B *ᵥ (∑ i, c i • u i)) ≤ r * ∑ i, |c i| := by exact combination_error_step (l2norm_combination_le h)

private lemma anchor_residual {α : Type*} {d m : ℕ} {f g : Rep α d} {ε δ : ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ u, l2norm (g u - Q *ᵥ f u) ≤ ε)
    {a : Fin m → α} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : ∀ i, l2norm (W *ᵥ f (a i) - g (a i)) ≤ δ) (i : Fin m) :
    l2norm (W *ᵥ f (a i) - Q *ᵥ f (a i)) ≤ δ + ε := by exact l2norm_sub_le_of_mid _ _ _ ε δ (hW i) (hQ _)

private lemma error_congr_glue {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {y z : Fin d → ℝ} {r : ℝ} (hy : y = z)
    (h : l2norm (A *ᵥ z - B *ᵥ z) ≤ r) : l2norm (A *ᵥ y - B *ᵥ y) ≤ r := by exact le_of_eq_of_le (Eq.trans (congrArg (fun x => PlatonicRep.AdapterTransfer.l2norm x) (congrArg (fun x => x - B *ᵥ y) (congrArg (fun x => A *ᵥ x) hy))) (congrArg (fun x => PlatonicRep.AdapterTransfer.l2norm x) (congrArg (fun x => A *ᵥ z - x) (Eq.symm (congrArg (fun x => B *ᵥ x) (Eq.symm hy)))))) h

private lemma combination_error_rep {α : Type*} {d m : ℕ} {f : Rep α d} {r : ℝ}
    {A B : Matrix (Fin d) (Fin d) ℝ} {a : Fin m → α} {c : Fin m → ℝ}
    (h : ∀ i, l2norm (A *ᵥ f (a i) - B *ᵥ f (a i)) ≤ r) :
    l2norm (A *ᵥ (∑ i, c i • f (a i)) - B *ᵥ (∑ i, c i • f (a i))) ≤ r * ∑ i, |c i| := by exact combination_error h

private lemma transfer_aux_step {α : Type*} {d m : ℕ} {f : Rep α d} {r : ℝ}
    {Q W : Matrix (Fin d) (Fin d) ℝ} {a : Fin m → α} {x : α} {c : Fin m → ℝ}
    (hr : ∀ i, l2norm (W *ᵥ f (a i) - Q *ᵥ f (a i)) ≤ r) (hx : f x = ∑ i, c i • f (a i)) :
    l2norm (W *ᵥ f x - Q *ᵥ f x) ≤ r * ∑ i, |c i| := by exact error_congr_glue hx (combination_error_step (l2norm_combination_le hr))

private lemma quantitative_transfer_aux {α : Type*} {d m : ℕ} {f g : Rep α d} {ε δ : ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ u, l2norm (g u - Q *ᵥ f u) ≤ ε)
    {a : Fin m → α} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : ∀ i, l2norm (W *ᵥ f (a i) - g (a i)) ≤ δ) {x : α} {c : Fin m → ℝ}
    (hx : f x = ∑ i, c i • f (a i)) :
    l2norm (W *ᵥ f x - Q *ᵥ f x) ≤ (δ + ε) * ∑ i, |c i| := by exact transfer_aux_step (anchor_residual hQ hW) hx

private lemma l2norm_sub_comm_le {d : ℕ} {u v : Fin d → ℝ} {r : ℝ} (h : l2norm (u - v) ≤ r) :
    l2norm (v - u) ≤ r := by
      rw [l2norm_sub_comm]
      linarith [l2norm_sub_comm v v]

private lemma l2norm_mid {d : ℕ} {u v w : Fin d → ℝ} {ε δ : ℝ} (h₁ : l2norm (u - v) ≤ δ)
    (h₂ : l2norm (v - w) ≤ ε) : l2norm (u - w) ≤ δ + ε := by exact le_trans (l2norm_sub_triangle u v w) (add_le_add h₁ h₂)

private lemma residual_swap {α : Type*} {d : ℕ} {f g : Rep α d} {ε : ℝ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : ∀ u, l2norm (g u - Q *ᵥ f u) ≤ ε) {x : α} : l2norm (Q *ᵥ f x - g x) ≤ ε := by exact l2norm_sub_comm_le (hQ x)

private lemma transfer_fixed_step {α : Type*} {d m : ℕ} {f g : Rep α d} {ε δ : ℝ}
    {Q W : Matrix (Fin d) (Fin d) ℝ} {a : Fin m → α} {x : α} {c : Fin m → ℝ}
    (hQ : ∀ u, l2norm (g u - Q *ᵥ f u) ≤ ε)
    (hW : ∀ i, l2norm (W *ᵥ f (a i) - g (a i)) ≤ δ) (hx : f x = ∑ i, c i • f (a i))
    (hs : l2norm (Q *ᵥ f x - g x) ≤ ε) :
    l2norm (W *ᵥ f x - g x) ≤ (δ + ε) * ∑ i, |c i| + ε := by exact l2norm_mid (quantitative_transfer_aux hQ hW hx) hs

private lemma quantitative_transfer_fixed {α : Type*} {d m : ℕ} {f g : Rep α d} {ε δ : ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ u, l2norm (g u - Q *ᵥ f u) ≤ ε)
    {a : Fin m → α} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : ∀ i, l2norm (W *ᵥ f (a i) - g (a i)) ≤ δ) {x : α} {c : Fin m → ℝ}
    (hx : f x = ∑ i, c i • f (a i)) :
    l2norm (W *ᵥ f x - g x) ≤ (δ + ε) * ∑ i, |c i| + ε := by exact transfer_fixed_step hQ hW hx (residual_swap hQ)

private lemma le_add_swap {x y z : ℝ} (h : x ≤ y + z) : x ≤ z + y := by exact by linarith

private lemma tfs2 {α : Type*} {d m : ℕ} {f g : Rep α d} {ε δ : ℝ}
    {Q W : Matrix (Fin d) (Fin d) ℝ} {a : Fin m → α} {x : α} {c : Fin m → ℝ}
    (hQ : ∀ u, l2norm (g u - Q *ᵥ f u) ≤ ε)
    (hW : ∀ i, l2norm (W *ᵥ f (a i) - g (a i)) ≤ δ) (hx : f x = ∑ i, c i • f (a i))
    (hr : l2norm (Q *ᵥ f x - g x) ≤ ε) :
    l2norm (W *ᵥ f x - g x) ≤ ε + (δ + ε) * ∑ i, |c i| := by exact le_add_swap (transfer_fixed_step hQ hW hx hr)

private lemma transfer_swapped {α : Type*} {d m : ℕ} {f g : Rep α d} {ε δ : ℝ}
    {Q W : Matrix (Fin d) (Fin d) ℝ} {a : Fin m → α} {x : α} {c : Fin m → ℝ}
    (hQ : ∀ u, l2norm (g u - Q *ᵥ f u) ≤ ε)
    (hW : ∀ i, l2norm (W *ᵥ f (a i) - g (a i)) ≤ δ) (hx : f x = ∑ i, c i • f (a i)) :
    l2norm (W *ᵥ f x - g x) ≤ ε + (δ + ε) * ∑ i, |c i| := by exact le_add_swap (quantitative_transfer_fixed hQ hW hx)

private lemma quantitative_transfer_and {α : Type*} {d m : ℕ} {f g : Rep α d} {ε δ : ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : IsOrthogonal Q ∧ ∀ u, l2norm (g u - Q *ᵥ f u) ≤ ε)
    {a : Fin m → α} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : ∀ i, l2norm (W *ᵥ f (a i) - g (a i)) ≤ δ) {x : α} {c : Fin m → ℝ}
    (hx : f x = ∑ i, c i • f (a i)) :
    l2norm (W *ᵥ f x - g x) ≤ ε + (δ + ε) * ∑ i, |c i| := by exact transfer_swapped hQ.2 hW hx

/-- **Quantitative OOD transfer.** Alignment defect `ε`, anchor residual `δ`, and the `ℓ¹` size of
the anchor expansion of the test input control the adapter error on that input. -/
theorem quantitative_transfer {α : Type*} {d m : ℕ} (f g : Rep α d) (ε δ : ℝ)
    (hplat : ∃ Q : Matrix (Fin d) (Fin d) ℝ, IsOrthogonal Q ∧ ∀ u, l2norm (g u - Q *ᵥ f u) ≤ ε)
    (a : Fin m → α) (W : Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ i, l2norm (W *ᵥ f (a i) - g (a i)) ≤ δ) (x : α) (c : Fin m → ℝ)
    (hx : f x = ∑ i, c i • f (a i)) :
    l2norm (W *ᵥ f x - g x) ≤ ε + (δ + ε) * ∑ i, |c i| := by
      (
        obtain ⟨Q, hplat1, hplat2⟩ := hplat
        exact quantitative_transfer_and ⟨hplat1, hplat2⟩ hW hx
      )

private lemma lipschitz_glue {x y z L : ℝ} (h : x ≤ L * y) (e : y ≤ z) (hL : 0 ≤ L) : x ≤ L * z := by exact le_trans h (mul_le_mul_of_nonneg_left e hL)

private lemma lipschitz_step {d : ℕ} {s : (Fin d → ℝ) → ℝ} {L r : ℝ} {u v : Fin d → ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u v, |s u - s v| ≤ L * l2norm (u - v)) (h : l2norm (u - v) ≤ r) :
    |s u - s v| ≤ L * r := by exact lipschitz_glue (hLip u v) h hL

private lemma quantitative_transfer_i {α : Type*} {d m : ℕ} {f g : Rep α d} {ε δ : ℝ}
    (hplat : ∃ Q : Matrix (Fin d) (Fin d) ℝ, IsOrthogonal Q ∧ ∀ u, l2norm (g u - Q *ᵥ f u) ≤ ε)
    {W : Matrix (Fin d) (Fin d) ℝ} {a : Fin m → α} {x : α} {c : Fin m → ℝ}
    (hW : ∀ i, l2norm (W *ᵥ f (a i) - g (a i)) ≤ δ) (hx : f x = ∑ i, c i • f (a i)) :
    l2norm (W *ᵥ f x - g x) ≤ ε + (δ + ε) * ∑ i, |c i| := by apply quantitative_transfer <;> assumption

/-- **Quantitative skill transfer** for `L`-Lipschitz downstream skills. -/
theorem quantitative_skill_transfer {α : Type*} {d m : ℕ} (f g : Rep α d) (ε δ : ℝ)
    (hplat : ∃ Q : Matrix (Fin d) (Fin d) ℝ, IsOrthogonal Q ∧ ∀ u, l2norm (g u - Q *ᵥ f u) ≤ ε)
    (a : Fin m → α) (W : Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ i, l2norm (W *ᵥ f (a i) - g (a i)) ≤ δ) (x : α) (c : Fin m → ℝ)
    (hx : f x = ∑ i, c i • f (a i)) (skillFn : (Fin d → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ u v, |skillFn u - skillFn v| ≤ L * l2norm (u - v)) :
    |skillFn (W *ᵥ f x) - skillFn (g x)| ≤ L * (ε + (δ + ε) * ∑ i, |c i|) := by
      obtain ⟨Q, hplatw⟩ := hplat
      obtain ⟨hplatwa, hplatwb⟩ := hplatw
      exact PlatonicRep.AdapterTransfer.lipschitz_glue (hLip (W *ᵥ f x) (g x)) (PlatonicRep.AdapterTransfer.transfer_swapped hplatwb hW hx) hL

/-! ### Orthogonal Procrustes -/

/-- Squared stitching loss of an adapter on a batch. -/
noncomputable def stitchLoss {α : Type*} {n d : ℕ} (f g : Rep α d) (pts : Fin n → α)
    (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, l2norm (Q *ᵥ f (pts i) - g (pts i)) ^ 2

/-- Alignment correlation of an adapter on a batch. -/
def alignCorr {α : Type*} {n d : ℕ} (f g : Rep α d) (pts : Fin n → α)
    (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, (Q *ᵥ f (pts i)) ⬝ᵥ g (pts i)

/-- Cross-covariance `∑ᵢ g(xᵢ) f(xᵢ)ᵀ`. -/
def crossCov {α : Type*} {n d : ℕ} (f g : Rep α d) (pts : Fin n → α) :
    Matrix (Fin d) (Fin d) ℝ := ∑ i, vecMulVec (g (pts i)) (f (pts i))

private lemma sum_mul_self_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ ∑ i, v i * v i := by exact Finset.sum_nonneg fun i a => mul_self_nonneg _

private lemma dotProduct_self_nonneg' {d : ℕ} (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v := by apply sum_mul_self_nonneg

private lemma l2norm_sq {d : ℕ} (v : Fin d → ℝ) : l2norm v ^ 2 = v ⬝ᵥ v := by exact Real.sq_sqrt (dotProduct_self_nonneg' v)

private lemma mulVec_dotProduct_mulVec {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1)
    (u v : Fin d → ℝ) : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by simp_all [dotProduct_mulVec, vecMul_mulVec]

private lemma sub_dotProduct_sub_self {d : ℕ} (u v : Fin d → ℝ) :
    (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u + v ⬝ᵥ v - 2 * (u ⬝ᵥ v) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      simp only [dotProduct_comm] at *
      ring1

private lemma osd_glue {x a a' b c : ℝ} (h : x = a + b - c) (e : a = a') : x = a' + b - c := by exact Eq.trans h (congrArg (fun x => x - c) (congrArg (fun x => x + b) e))

private lemma orthogonal_sub_dotProduct_self {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1)
    (u v : Fin d → ℝ) : (Q *ᵥ u - v) ⬝ᵥ (Q *ᵥ u - v) = u ⬝ᵥ u + v ⬝ᵥ v - 2 * ((Q *ᵥ u) ⬝ᵥ v) := by exact osd_glue (sub_dotProduct_sub_self _ v) (mulVec_dotProduct_mulVec hQ u u)

private lemma lso1 {d : ℕ} {u v : Fin d → ℝ} {t : ℝ} :
    l2norm u ^ 2 + l2norm v ^ 2 - t = u ⬝ᵥ u + v ⬝ᵥ v - t := by simp [l2norm_sq]

private lemma rtr3 {x y z w : ℝ} (h : x = y) (h' : y = z) (e : w = z) : x = w := by exact by linarith

private lemma l2norm_sq_orthogonal_sub {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1)
    (u v : Fin d → ℝ) :
    l2norm (Q *ᵥ u - v) ^ 2 = l2norm u ^ 2 + l2norm v ^ 2 - 2 * ((Q *ᵥ u) ⬝ᵥ v) := by exact rtr3 (l2norm_sq _) (orthogonal_sub_dotProduct_self hQ u v) lso1

private lemma sum_add_sub_two_mul {n : ℕ} (a b c : Fin n → ℝ) :
    ∑ i, (a i + b i - 2 * c i) = ∑ i, a i + ∑ i, b i - 2 * ∑ i, c i := by
      have key : ∑ i : Fin n, (a i + (b i + (-2 * c i + -1 * (a i + b i - 2 * c i)))) = (0 : ℝ) := Finset.sum_eq_zero fun i _ => by ring
      have key_sum : ∑ i : Fin n, (a i + (b i + (-2 * c i + -1 * (a i + b i - 2 * c i)))) = ∑ i : Fin n, a i + (∑ i : Fin n, b i + (-2 * ∑ i : Fin n, c i + -1 * ∑ i : Fin n, (a i + b i - 2 * c i))) := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)))))
      linear_combination key_sum - key

private lemma stx1 {n d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (u v : Fin n → Fin d → ℝ) :
    ∑ i, l2norm (Q *ᵥ u i - v i) ^ 2 =
      ∑ i, (l2norm (u i) ^ 2 + l2norm (v i) ^ 2 - 2 * ((Q *ᵥ u i) ⬝ᵥ v i)) := by exact Finset.sum_congr rfl fun x a => l2norm_sq_orthogonal_sub hQ _ _

private lemma stx2 {n d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (u v : Fin n → Fin d → ℝ) :
    ∑ i, l2norm (Q *ᵥ u i - v i) ^ 2 =
      ∑ i, l2norm (u i) ^ 2 + ∑ i, l2norm (v i) ^ 2 - 2 * ∑ i, (Q *ᵥ u i) ⬝ᵥ v i := by exact rtr3 (stx1 hQ u v) (sum_add_sub_two_mul _ _ _) rfl

private lemma stx3 {α : Type*} {n d : ℕ} (f g : Rep α d) (pts : Fin n → α)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) :
    ∑ i, l2norm (Q *ᵥ f (pts i) - g (pts i)) ^ 2 =
      ∑ i, l2norm (f (pts i)) ^ 2 + ∑ i, l2norm (g (pts i)) ^ 2 -
        2 * ∑ i, (Q *ᵥ f (pts i)) ⬝ᵥ g (pts i) := by exact stx2 hQ _ _

/-- Exact loss decomposition for orthogonal adapters. -/
theorem stitchLoss_orthogonal {α : Type*} {n d : ℕ} (f g : Rep α d) (pts : Fin n → α)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) :
    stitchLoss f g pts Q =
      ∑ i, l2norm (f (pts i)) ^ 2 + ∑ i, l2norm (g (pts i)) ^ 2 - 2 * alignCorr f g pts Q := by
  exact stx3 f g pts hQ

private lemma eq_of_eq_eq_right {x y z : ℝ} (h : x = y) (e : z = y) : x = z := by exact Eq.trans h (Eq.symm e)

private lemma trace_mul_vecMulVec_eq {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} {u v : Fin d → ℝ} :
    (P * vecMulVec v u).trace = (P *ᵥ v) ⬝ᵥ u := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, trace_vecMulVec, trace_add, trace_sub, trace_smul, trace_one]

private lemma mulVec_dotProduct_swap {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} {u v : Fin d → ℝ} :
    (Q *ᵥ u) ⬝ᵥ v = (Qᵀ *ᵥ v) ⬝ᵥ u := by
      rw [transpose_mulVec_dotProduct]
      apply dotProduct_comm

private lemma mulVec_dotProduct_eq_trace {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} {u v : Fin d → ℝ} :
    (Q *ᵥ u) ⬝ᵥ v = (Qᵀ * vecMulVec v u).trace := by exact eq_of_eq_eq_right mulVec_dotProduct_swap trace_mul_vecMulVec_eq

private lemma trace_mul_sum {n d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (M : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    (P * ∑ i, M i).trace = ∑ i, (P * M i).trace := by simp only [Matrix.mul_sum, trace_sum]

private lemma alignCorr_eq_trace {α : Type*} {n d : ℕ} {f g : Rep α d} {pts : Fin n → α}
    {Q : Matrix (Fin d) (Fin d) ℝ} : alignCorr f g pts Q = (Qᵀ * crossCov f g pts).trace := by
  simp only [alignCorr, crossCov, trace_mul_sum, mulVec_dotProduct_eq_trace]

private lemma trace_mul_diagonal {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} :
    (M * Matrix.diagonal σ).trace = ∑ j, M j j * σ j := by simp only [trace, diag_apply, mul_diagonal]

private lemma mul_assoc_four {d : ℕ} {A U D B : Matrix (Fin d) (Fin d) ℝ} : A * (U * D * B) = A * U * D * B := by simp [Matrix.mul_assoc]

private lemma mul_assoc_four' {d : ℕ} {A U D B : Matrix (Fin d) (Fin d) ℝ} : B * (A * U * D) = B * A * U * D := by simp [Matrix.mul_assoc]

private lemma trace_glue {d : ℕ} {X Y Z T : Matrix (Fin d) (Fin d) ℝ} (e : X = Y) (h : Y.trace = Z.trace)
    (k : Z = T) : X.trace = T.trace := by exact Eq.trans (Eq.trans (congrArg (fun x => x.trace) e) h) (congrArg (fun x => x.trace) k)

private lemma trace_cycle_four {d : ℕ} {A U D B : Matrix (Fin d) (Fin d) ℝ} :
    (A * (U * D * B)).trace = (B * A * U * D).trace := by exact trace_glue mul_assoc_four (trace_mul_comm _ B) mul_assoc_four

private lemma trace_svd_cycle {d : ℕ} {Q U V D : Matrix (Fin d) (Fin d) ℝ} :
    (Qᵀ * (U * D * Vᵀ)).trace = (Vᵀ * Qᵀ * U * D).trace := by exact trace_cycle_four

private lemma trace_svd {d : ℕ} {Q U V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} :
    (Qᵀ * (U * Matrix.diagonal σ * Vᵀ)).trace = ∑ j, (Vᵀ * Qᵀ * U) j j * σ j := by exact Eq.trans trace_svd_cycle trace_mul_diagonal

private lemma eq_of_eq_eq_left {x y z : ℝ} (h : z = x) (e : z = y) : x = y := by exact Eq.trans (Eq.symm h) e

private lemma transpose_mul_self_diag {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} {j : Fin d} :
    (Rᵀ * R) j j = ∑ i, R i j ^ 2 := by simp only [Matrix.mul_apply, transpose_apply, pow_two]

private lemma diag_eq_one_of_eq_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M = 1) (j : Fin d) : M j j = 1 := by
  subst hM
  apply one_apply_eq

private lemma sum_sq_col_of_orthogonal {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1)
    (j : Fin d) : ∑ i, R i j ^ 2 = 1 := by exact eq_of_eq_eq_left transpose_mul_self_diag (diag_eq_one_of_eq_one hR j)

private lemma sls {d : ℕ} (y : Fin d → ℝ) (h : ∀ i, 0 ≤ y i) (j : Fin d) : y j ≤ ∑ i, y i := by exact Finset.single_le_sum (fun i a => h i) (Finset.mem_univ j)

private lemma sqp_nn {d : ℕ} (x : Fin d → ℝ) : ∀ i, 0 ≤ (x ^ 2) i := by simp [sq_nonneg]

private lemma sqp_le {d : ℕ} (x : Fin d → ℝ) (j : Fin d) : (x ^ 2) j ≤ ∑ i, (x ^ 2) i := by exact sls _ (sqp_nn x) j

private lemma sq_le_sum_sq {d : ℕ} (x : Fin d → ℝ) (j : Fin d) : x j ^ 2 ≤ ∑ i, x i ^ 2 := by exact sqp_le x j

private lemma diagT_le {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    Rᵀ j j ^ 2 ≤ ∑ i, Rᵀ j i ^ 2 := by exact sq_le_sum_sq _ j

private lemma diag_sq_le_sum {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} {j : Fin d} : R j j ^ 2 ≤ ∑ i, R i j ^ 2 := by exact diagT_le R j

private lemma diag_sq_le_one_of_orthogonal {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1)
    (j : Fin d) : R j j ^ 2 ≤ 1 := by exact le_of_le_of_eq diag_sq_le_sum (sum_sq_col_of_orthogonal hR j)

private lemma le_one_of_sq_le_one_real {x : ℝ} (h : x ^ 2 ≤ 1) : x ≤ 1 := by nlinarith [sq_nonneg (x - 1)]

private lemma diag_le_one_of_orthogonal {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1)
    (j : Fin d) : R j j ≤ 1 := by exact le_one_of_sq_le_one_real (diag_sq_le_one_of_orthogonal hR j)

private lemma isOrthogonal_transpose_left {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (h : IsOrthogonal Q) :
    (Qᵀ)ᵀ * Qᵀ = 1 := by exact h.2

private lemma transpose_mul_mul_mul {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} :
    (A * B)ᵀ * (A * B) = Bᵀ * (Aᵀ * A) * B := by simp only [transpose_mul, Matrix.mul_assoc]

private lemma sandwich_one {d : ℕ} {B M X : Matrix (Fin d) (Fin d) ℝ} (e : X = Bᵀ * M * B) (hM : M = 1)
    (hB : Bᵀ * B = 1) : X = 1 := by
      ext i j
      simp [e, hM, hB]

private lemma orthogonal_mul_two {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ * A = 1)
    (hB : Bᵀ * B = 1) : (A * B)ᵀ * (A * B) = 1 := by exact sandwich_one transpose_mul_mul_mul hA hB

private lemma orthogonal_mul_three {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ * A = 1)
    (hB : Bᵀ * B = 1) (hC : Cᵀ * C = 1) : (A * B * C)ᵀ * (A * B * C) = 1 := by exact orthogonal_mul_two (orthogonal_mul_two hA hB) hC

private lemma rotated_transpose_mul_self {d : ℕ} {Q U V : Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsOrthogonal Q) (hU : IsOrthogonal U) (hV : IsOrthogonal V) :
    (Vᵀ * Qᵀ * U)ᵀ * (Vᵀ * Qᵀ * U) = 1 := by exact orthogonal_mul_three hV.2 hQ.2 hU.1

private lemma mul_transpose_left_one {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsOrthogonal U) (hV : IsOrthogonal V) : (U * Vᵀ)ᵀ * (U * Vᵀ) = 1 := by exact orthogonal_mul_two hU.1 hV.2

private lemma mul_transpose_isOrthogonal {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsOrthogonal U) (hV : IsOrthogonal V) : IsOrthogonal (U * Vᵀ) := by exact isOrthogonal_of_transpose_mul (mul_transpose_left_one hU hV)

private lemma trace_subst_glue {d : ℕ} {P X Y : Matrix (Fin d) (Fin d) ℝ} {x z : ℝ} (e : x = (P * X).trace)
    (h : X = Y) (k : (P * Y).trace = z) : x = z := by exact Eq.trans (Eq.trans e (congrArg (fun x => x.trace) (congrArg (fun x => P * x) h))) k

private lemma alignCorr_eq_sum {α : Type*} {n d : ℕ} {f g : Rep α d} {pts : Fin n → α}
    {U V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hsvd : crossCov f g pts = U * Matrix.diagonal σ * Vᵀ) {Q : Matrix (Fin d) (Fin d) ℝ} :
    alignCorr f g pts Q = ∑ j, (Vᵀ * Qᵀ * U) j j * σ j := by exact trace_subst_glue alignCorr_eq_trace hsvd trace_svd

private lemma rotated_star_assoc {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ} :
    Vᵀ * (U * Vᵀ)ᵀ * U = (Vᵀ * V) * (Uᵀ * U) := by simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

private lemma eq_one_of_mul_one_one {d : ℕ} {X A B : Matrix (Fin d) (Fin d) ℝ} (e : X = A * B) (hA : A = 1)
    (hB : B = 1) : X = 1 := by
      ext i j
      simp [e, hA, hB]

private lemma rotated_star {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsOrthogonal U) (hV : IsOrthogonal V) : Vᵀ * (U * Vᵀ)ᵀ * U = 1 := by exact eq_one_of_mul_one_one rotated_star_assoc hV.1 hU.1

private lemma rotated_diag_le {d : ℕ} {Q U V : Matrix (Fin d) (Fin d) ℝ} (hU : IsOrthogonal U)
    (hV : IsOrthogonal V) (hQ : IsOrthogonal Q) (j : Fin d) : (Vᵀ * Qᵀ * U) j j ≤ 1 := by exact diag_le_one_of_orthogonal (rotated_transpose_mul_self hQ hU hV) j

private lemma rotated_term_le {d : ℕ} {Q U V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hU : IsOrthogonal U) (hV : IsOrthogonal V) (hσ : ∀ j, 0 ≤ σ j) (hQ : IsOrthogonal Q) (j : Fin d) :
    (Vᵀ * Qᵀ * U) j j * σ j ≤ σ j := by exact mul_le_of_le_one_left (hσ j) (rotated_diag_le hU hV hQ j)

private lemma le_sum_glue {d : ℕ} {x : ℝ} {t s : Fin d → ℝ} (e : x = ∑ j, t j) (h : ∀ j, t j ≤ s j) :
    x ≤ ∑ j, s j := by
      subst e
      aesop (add safe Finset.sum_le_sum)

private lemma alignCorr_le {α : Type*} {n d : ℕ} {f g : Rep α d} {pts : Fin n → α}
    {U V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} (hU : IsOrthogonal U) (hV : IsOrthogonal V)
    (hσ : ∀ j, 0 ≤ σ j) (hsvd : crossCov f g pts = U * Matrix.diagonal σ * Vᵀ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : IsOrthogonal Q) :
    alignCorr f g pts Q ≤ ∑ j, σ j := by exact le_sum_glue (alignCorr_eq_sum hsvd) (rotated_term_le hU hV hσ hQ)

private lemma sum_diag_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} (hM : M = 1) :
    ∑ j, M j j * σ j = ∑ j, σ j := by
      subst hM
      simp only [one_apply_eq, one_mul]

private lemma sum_rotated_star {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} (hU : IsOrthogonal U)
    (hV : IsOrthogonal V) : ∑ j, (Vᵀ * (U * Vᵀ)ᵀ * U) j j * σ j = ∑ j, σ j := by exact sum_diag_one (rotated_star hU hV)

private lemma alignCorr_star {α : Type*} {n d : ℕ} {f g : Rep α d} {pts : Fin n → α}
    {U V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} (hU : IsOrthogonal U) (hV : IsOrthogonal V)
    (hsvd : crossCov f g pts = U * Matrix.diagonal σ * Vᵀ) :
    alignCorr f g pts (U * Vᵀ) = ∑ j, σ j := by exact Eq.trans (alignCorr_eq_sum hsvd) (sum_rotated_star hU hV)

private lemma loss_glue {x y k a b : ℝ} (hx : x = k - 2 * a) (hy : y = k - 2 * b) (h : b ≤ a) : x ≤ y := by exact le_of_le_of_eq (le_of_eq_of_le hx (sub_le_sub_left (mul_le_mul_of_nonneg_left h (by positivity)) k)) (Eq.symm hy)

private lemma stitchLoss_of_isOrthogonal {α : Type*} {n d : ℕ} {f g : Rep α d} {pts : Fin n → α}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : IsOrthogonal Q) : stitchLoss f g pts Q =
      ∑ i, l2norm (f (pts i)) ^ 2 + ∑ i, l2norm (g (pts i)) ^ 2 - 2 * alignCorr f g pts Q := by exact stitchLoss_orthogonal f g pts Q hQ.1

private lemma stitchLoss_le_of_alignCorr_le {α : Type*} {n d : ℕ} {f g : Rep α d} {pts : Fin n → α}
    {P Q : Matrix (Fin d) (Fin d) ℝ} (hP : IsOrthogonal P) (hQ : IsOrthogonal Q)
    (h : alignCorr f g pts Q ≤ alignCorr f g pts P) :
    stitchLoss f g pts P ≤ stitchLoss f g pts Q := by exact loss_glue (stitchLoss_of_isOrthogonal hP) (stitchLoss_of_isOrthogonal hQ) h

private lemma and_four {p q r s : Prop} (hp : p) (hq : q) (hr : r) (hs : s) : p ∧ q ∧ r ∧ s := by
  refine ⟨?_, ?_⟩
  · assumption
  · refine ⟨?_, ?_⟩
    · assumption
    · refine ⟨?_, ?_⟩
      · assumption
      · assumption

private lemma le_eq_glue {x y z : ℝ} (h : x ≤ z) (e : y = z) : x ≤ y := by exact le_of_le_of_eq h (Eq.symm e)

private lemma alignCorr_le_star {α : Type*} {n d : ℕ} {f g : Rep α d} {pts : Fin n → α}
    {U V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} (hU : IsOrthogonal U) (hV : IsOrthogonal V)
    (hσ : ∀ j, 0 ≤ σ j) (hsvd : crossCov f g pts = U * Matrix.diagonal σ * Vᵀ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : IsOrthogonal Q) :
    alignCorr f g pts Q ≤ alignCorr f g pts (U * Vᵀ) := by exact le_eq_glue (alignCorr_le hU hV hσ hsvd Q hQ) (alignCorr_star hU hV hsvd)

private lemma procrustes_loss {α : Type*} {n d : ℕ} {f g : Rep α d} {pts : Fin n → α}
    {U V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} (hU : IsOrthogonal U) (hV : IsOrthogonal V)
    (hσ : ∀ j, 0 ≤ σ j) (hsvd : crossCov f g pts = U * Matrix.diagonal σ * Vᵀ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : IsOrthogonal Q) :
    stitchLoss f g pts (U * Vᵀ) ≤ stitchLoss f g pts Q := by exact stitchLoss_le_of_alignCorr_le (mul_transpose_isOrthogonal hU hV) hQ (alignCorr_le_star hU hV hσ hsvd hQ)

/-- **Orthogonal Procrustes.** From an SVD of the cross-covariance, `U Vᵀ` is orthogonal, attains
correlation `∑ σ`, and no orthogonal adapter has larger correlation or smaller loss. -/
theorem procrustes_optimal {α : Type*} {n d : ℕ} (f g : Rep α d) (pts : Fin n → α)
    (U V : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ) (hU : IsOrthogonal U) (hV : IsOrthogonal V)
    (hσ : ∀ j, 0 ≤ σ j) (hsvd : crossCov f g pts = U * Matrix.diagonal σ * Vᵀ) :
    IsOrthogonal (U * Vᵀ) ∧ alignCorr f g pts (U * Vᵀ) = ∑ j, σ j ∧
      (∀ Q, IsOrthogonal Q → alignCorr f g pts Q ≤ ∑ j, σ j) ∧
      ∀ Q, IsOrthogonal Q → stitchLoss f g pts (U * Vᵀ) ≤ stitchLoss f g pts Q := by exact ⟨mul_transpose_isOrthogonal hU hV, alignCorr_star hU hV hsvd, alignCorr_le hU hV hσ hsvd, procrustes_loss hU hV hσ hsvd⟩

/-! ### No-Go: anchor starvation -/

/-- Householder reflection `1 - 2 e eᵀ`. -/
def householder {d : ℕ} (e : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (2 : ℝ) • vecMulVec e e

private lemma vecMulVec_self_mulVec {d : ℕ} (e v : Fin d → ℝ) : vecMulVec e e *ᵥ v = (v ⬝ᵥ e) • e := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  simp only [dotProduct_comm] at *

private lemma one_sub_smul_mulVec {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (1 - (2 : ℝ) • P) *ᵥ v = v - (2 : ℝ) • (P *ᵥ v) := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]

private lemma householder_mulVec {d : ℕ} (e v : Fin d → ℝ) :
    householder e *ᵥ v = v - (2 * (v ⬝ᵥ e)) • e := by simp only [householder, one_sub_smul_mulVec, vecMulVec_self_mulVec, smul_smul]

private lemma householder_transpose {d : ℕ} {e : Fin d → ℝ} : (householder e)ᵀ = householder e := by simp [householder]

private lemma vecMulVec_self_mul_self {d : ℕ} {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    vecMulVec e e * vecMulVec e e = vecMulVec e e := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, he]
      module

private lemma osx1 {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} : (1 - A) * (1 - A) = 1 - A - A + A * A := by grind (splits := 4) (ematch := 3)

private lemma osx2 {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} :
    ((2 : ℝ) • P) * ((2 : ℝ) • P) = (4 : ℝ) • (P * P) := by
      ext i j
      simp
      ring

private lemma osx3 {d : ℕ} {P X Y Z : Matrix (Fin d) (Fin d) ℝ} (h : X = 1 - (2 : ℝ) • P - (2 : ℝ) • P + Y)
    (e : Y = (4 : ℝ) • Z) : X = 1 - (4 : ℝ) • P + (4 : ℝ) • Z := by
      ext i j
      simp [h, e]
      ring

private lemma one_sub_two_smul_expand {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} :
    (1 - (2 : ℝ) • P) * (1 - (2 : ℝ) • P) = 1 - (4 : ℝ) • P + (4 : ℝ) • (P * P) := by exact osx3 osx1 osx2

private lemma one_sub_four_glue {d : ℕ} {P X Y : Matrix (Fin d) (Fin d) ℝ} (e : Y = 1 - (4 : ℝ) • P + (4 : ℝ) • X)
    (h : X = P) : Y = 1 := by
      ext i j
      simp [e, h]

private lemma one_sub_two_smul_sq {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P * P = P) :
    (1 - (2 : ℝ) • P) * (1 - (2 : ℝ) • P) = 1 := by exact one_sub_four_glue one_sub_two_smul_expand hP

private lemma transpose_mul_glue {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hT : Hᵀ = H) (h : H * H = 1) : Hᵀ * H = 1 := by exact Eq.trans (congrArg (fun x => x * H) hT) h

private lemma householder_sq {d : ℕ} {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    householder e * householder e = 1 := by exact one_sub_two_smul_sq (vecMulVec_self_mul_self he)

private lemma householder_orthogonal {d : ℕ} {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    (householder e)ᵀ * householder e = 1 := by exact transpose_mul_glue householder_transpose (householder_sq he)

private lemma axis_dotProduct {d : ℕ} {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) (c : ℝ) : (c • e) ⬝ᵥ e = c := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, he]
  ring1

private lemma axis_sub {d : ℕ} (e : Fin d → ℝ) (c : ℝ) :
    c • e - (2 * c) • e - c • e = (-2 : ℝ) • (c • e) := by
      funext x
      simp
      ring

private lemma haxis_glue {d : ℕ} {x e : Fin d → ℝ} {c t : ℝ} (h : x = c • e - (2 * t) • e) (ht : t = c) :
    x - c • e = (-2 : ℝ) • (c • e) := by
      funext x1
      simp [h, ht]
      ring

private lemma householder_axis_error {d : ℕ} {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) {c : ℝ} :
    householder e *ᵥ (c • e) - c • e = (-2 : ℝ) • (c • e) := by exact haxis_glue (householder_mulVec e _) (axis_dotProduct he c)

private lemma l2norm_unit {d : ℕ} {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) : l2norm e = 1 := by simp [l2norm, he]

private lemma abs_pos_glue {x c t : ℝ} (e : x = |c| * t) (ht : t = 1) (hc : c ≠ 0) : 0 < x := by grind

private lemma l2norm_smul_i {d : ℕ} {c : ℝ} {v : Fin d → ℝ} : l2norm (c • v) = |c| * l2norm v := by simp only [l2norm_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

private lemma l2norm_axis_pos {d : ℕ} {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) {c : ℝ} (hc : c ≠ 0) :
    0 < l2norm (c • e) := by exact abs_pos_glue l2norm_smul_i (l2norm_unit he) hc

private lemma hfix_glue {d : ℕ} {x v e : Fin d → ℝ} {c : ℝ} (h : x = v - (2 * c) • e) (hc : c = 0) :
    x = v := by
      funext x1
      simp_all

private lemma householder_fix {d : ℕ} {e v : Fin d → ℝ} (hv : v ⬝ᵥ e = 0) :
    householder e *ᵥ v = v := by
      rw [householder_mulVec]
      aesop (add safe householder_mulVec)

private lemma l2norm_neg_two_glue {d : ℕ} {x y : Fin d → ℝ} (h : x = (-2 : ℝ) • y) :
    l2norm x = 2 * l2norm y := by
      subst h
      simp only [l2norm_smul, abs_neg, abs_two]

private lemma householder_axis_l2norm {d : ℕ} {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) {c : ℝ} :
    l2norm (householder e *ᵥ (c • e) - c • e) = 2 * l2norm (c • e) := by exact l2norm_neg_two_glue (householder_axis_error he)

private lemma and_four_d {p q r s : Prop} (hp : p) (hq : q) (hr : r) (hs : s) : p ∧ q ∧ r ∧ s := by
  refine ⟨?_, ?_⟩
  · assumption
  · refine ⟨?_, ?_⟩
    · assumption
    · refine ⟨?_, ?_⟩
      · assumption
      · assumption

private lemma starvation_kernel {α : Type*} {d : ℕ} {f g : Rep α d} (hgf : g = f) :
    ∀ x y, repKernel f x y = repKernel g x y := by
      intro x
      intro y
      subst hgf
      exact Eq.refl (repKernel g x y)

private lemma starvation_fit {α : Type*} {d : ℕ} {f g : Rep α d} (hgf : g = f)
    {S : Set α} {e : Fin d → ℝ} (hS : ∀ s ∈ S, f s ⬝ᵥ e = 0) :
    ∀ s ∈ S, householder e *ᵥ f s = g s := by
      intro s
      intro h
      subst hgf
      exact householder_fix (hS s h)

private lemma two_mul_pos_glue {x y : ℝ} (h : x = 2 * y) (hy : 0 < y) : x = 2 * y ∧ 0 < x := by
  refine ⟨?_, ?_⟩
  · subst h
    exact Eq.refl (2 * y)
  · linarith

private lemma starvation_axis {d : ℕ} {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) {c : ℝ} (hc : c ≠ 0) :
    l2norm (householder e *ᵥ (c • e) - c • e) = 2 * l2norm (c • e) ∧
      0 < l2norm (householder e *ᵥ (c • e) - c • e) := by exact ⟨(two_mul_pos_glue (householder_axis_l2norm he) (l2norm_axis_pos he hc)).1, (two_mul_pos_glue (householder_axis_l2norm he) (l2norm_axis_pos he hc)).2⟩

private lemma sv0 {d : ℕ} {e u : Fin d → ℝ} (he : e ⬝ᵥ e = 1) {c : ℝ} (hc : c ≠ 0) (hu : u = c • e) :
    l2norm (householder e *ᵥ u - u) = 2 * l2norm u ∧ 0 < l2norm (householder e *ᵥ u - u) := by
      refine ⟨?_, ?_⟩
      · subst hu
        exact householder_axis_l2norm he
      · subst hu
        (have h_inst := starvation_axis he hc; simp only [h_inst])
        obtain ⟨h_insta, h_instb⟩ := h_inst
        exact of_eq_true (Eq.trans (congrArg (LT.lt 0) (Eq.symm h_insta)) (eq_true h_instb))

private lemma starvation_vec {d : ℕ} {e u v : Fin d → ℝ} (he : e ⬝ᵥ e = 1) {c : ℝ} (hc : c ≠ 0)
    (hu : u = c • e) (hv : v = u) :
    l2norm (householder e *ᵥ u - v) = 2 * l2norm u ∧ 0 < l2norm (householder e *ᵥ u - v) := by
      refine ⟨?_, ?_⟩
      · subst hu
        subst hv
        exact householder_axis_l2norm he
      · subst hu
        subst hv
        (have h_inst := starvation_axis he hc; simp only [h_inst])
        obtain ⟨h_insta, h_instb⟩ := h_inst
        exact of_eq_true (Eq.trans (congrArg (LT.lt 0) (Eq.symm h_insta)) (eq_true h_instb))

private lemma gfx {α : Type*} {d : ℕ} {f g : Rep α d} (h : g = f) {x : α} : g x = f x := by exact congrFun ‹_› ‹_›

private lemma svp {α : Type*} {d : ℕ} {f g : Rep α d} (hgf : g = f) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {x : α} {c : ℝ} (hc : c ≠ 0) (hx : f x = c • e) :
    l2norm (householder e *ᵥ f x - g x) = 2 * l2norm (f x) ∧
      0 < l2norm (householder e *ᵥ f x - g x) := by exact ⟨(starvation_vec he hc hx (gfx hgf)).1, (starvation_vec he hc hx (gfx hgf)).2⟩

/-- At the input `x` the adapter `H` misses `g` by a positive amount, namely by twice the norm of
the features `f x`. -/
def MissesAlong {α : Type*} {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (f g : Rep α d) (x : α) : Prop :=
  l2norm (H *ᵥ f x - g x) = 2 * l2norm (f x) ∧ 0 < l2norm (H *ᵥ f x - g x)

private lemma mal1 {α : Type*} {d : ℕ} {f g : Rep α d} (hgf : g = f) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {x : α} {c : ℝ} (hc : c ≠ 0) (hx : f x = c • e) : MissesAlong (householder e) f g x := by apply svp <;> assumption

private lemma mal2 {α : Type*} {d : ℕ} {f g : Rep α d} (hgf : g = f) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    ∀ x (c : ℝ), c ≠ 0 → f x = c • e → MissesAlong (householder e) f g x := by apply svp <;> assumption

private lemma starvation_error {α : Type*} {d : ℕ} {f g : Rep α d} (hgf : g = f)
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    ∀ x (c : ℝ), c ≠ 0 → f x = c • e →
      l2norm (householder e *ᵥ f x - g x) = 2 * l2norm (f x) ∧
        0 < l2norm (householder e *ᵥ f x - g x) := by exact mal2 ‹_› ‹_›

private lemma arc34 {α : Type*} {d : ℕ} {f g : Rep α d} (hgf : g = f)
    {S : Set α} {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) (hS : ∀ s ∈ S, f s ⬝ᵥ e = 0) :
      (∀ s ∈ S, householder e *ᵥ f s = g s) ∧
      ∀ x (c : ℝ), c ≠ 0 → f x = c • e →
        l2norm (householder e *ᵥ f x - g x) = 2 * l2norm (f x) ∧
          0 < l2norm (householder e *ᵥ f x - g x) := by exact ⟨starvation_fit hgf hS, fun x c a a1 => ⟨(starvation_error hgf he x c a a1).1, (starvation_error hgf he x c a a1).2⟩⟩

private lemma arc234 {α : Type*} {d : ℕ} {f g : Rep α d} (hgf : g = f)
    {S : Set α} {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) (hS : ∀ s ∈ S, f s ⬝ᵥ e = 0) :
      (householder e)ᵀ * householder e = 1 ∧
      (∀ s ∈ S, householder e *ᵥ f s = g s) ∧
      ∀ x (c : ℝ), c ≠ 0 → f x = c • e →
        l2norm (householder e *ᵥ f x - g x) = 2 * l2norm (f x) ∧
          0 < l2norm (householder e *ᵥ f x - g x) := by exact ⟨householder_orthogonal he, (arc34 hgf he hS).1, fun x c a a1 => ⟨(starvation_error hgf he x c a a1).1, (starvation_error hgf he x c a a1).2⟩⟩

private lemma and2 {p q : Prop} (hp : p) (hq : q) : p ∧ q := by
  refine ⟨?_, ?_⟩
  · assumption
  · assumption

/-- **Anchor starvation.** If all anchors lie in the hyperplane orthogonal to a unit vector `e`,
the Householder adapter is orthogonal and has zero anchor loss even for identical models, yet on
every input whose features are a nonzero real multiple of `e` its error is positive and equal to
twice the norm of the features. -/
theorem anchor_rank_deficiency_ood_catastrophe {α : Type*} {d : ℕ} (f g : Rep α d) (hgf : g = f)
    (S : Set α) (e : Fin d → ℝ) (he : e ⬝ᵥ e = 1) (hS : ∀ s ∈ S, f s ⬝ᵥ e = 0) :
    (∀ x y, repKernel f x y = repKernel g x y) ∧
      (householder e)ᵀ * householder e = 1 ∧
      (∀ s ∈ S, householder e *ᵥ f s = g s) ∧
      ∀ x (c : ℝ), c ≠ 0 → f x = c • e →
        l2norm (householder e *ᵥ f x - g x) = 2 * l2norm (f x) ∧
          0 < l2norm (householder e *ᵥ f x - g x) := by exact ⟨starvation_kernel hgf, (arc234 hgf he hS).1, (arc234 hgf he hS).2.1, fun x c a a1 => ⟨(starvation_error hgf he x c a a1).1, (starvation_error hgf he x c a a1).2⟩⟩

private lemma nogo_left : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![1, 0; 0, -1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Matrix.det_fin_three, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

private lemma nogo_right : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![1, 0; 0, -1])ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Matrix.det_fin_three, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

private lemma nogo_isOrthogonal : IsOrthogonal (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  (
    unfold IsOrthogonal
    exact ⟨nogo_left, nogo_right⟩
  )

private lemma nogo_anchor : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![1, 0] := by
  ext i
  fin_cases i <;> simp <;> ring

private lemma nogo_moved_value : ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1]) 1 = -1 := by simp

private lemma ne_of_apply_one {u : Fin 2 → ℝ} (h : u 1 = -1) : u ≠ ![0, 1] := by
  intro h1
  subst h1
  norm_num at *

private lemma nogo_moved : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1] ≠ ![0, 1] := by simp [ne_of_apply_one]

private lemma nogo_fit : ∀ s ∈ ({0} : Set (Fin 2)), (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
    (![![1, 0], ![0, 1]] : Rep (Fin 2) 2) s = (![![1, 0], ![0, 1]] : Rep (Fin 2) 2) s := by simpa using nogo_anchor

private lemma nogo_miss : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
    (![![1, 0], ![0, 1]] : Rep (Fin 2) 2) 1 ≠ (![![1, 0], ![0, 1]] : Rep (Fin 2) 2) 1 := by exact nogo_moved

private lemma nww {f : Rep (Fin 2) 2} {S : Set (Fin 2)} {W : Matrix (Fin 2) (Fin 2) ℝ} {y : Fin 2}
    (hS : S.Nonempty) (hW : IsOrthogonal W) (hfit : ∀ s ∈ S, W *ᵥ f s = f s)
    (hm : W *ᵥ f y ≠ f y) :
    ∃ (f g : Rep (Fin 2) 2) (S : Set (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ),
    S.Nonempty ∧ (∀ x y, repKernel f x y = repKernel g x y) ∧ IsOrthogonal W ∧
      (∀ s ∈ S, W *ᵥ f s = g s) ∧ ∃ x, W *ᵥ f x ≠ g x := by exact ⟨f, f, S, W, hS, fun x y1 => rfl, hW, hfit, y, hm⟩

private lemma nwA {f : Rep (Fin 2) 2}
    (hfit : ∀ s ∈ ({0} : Set (Fin 2)), (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ f s = f s)
    (hm : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ f 1 ≠ f 1) :
    ∃ (f g : Rep (Fin 2) 2) (S : Set (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ),
    S.Nonempty ∧ (∀ x y, repKernel f x y = repKernel g x y) ∧ IsOrthogonal W ∧
      (∀ s ∈ S, W *ᵥ f s = g s) ∧ ∃ x, W *ᵥ f x ≠ g x := by exact ⟨f, f, _, _, Set.singleton_nonempty _, fun x y => rfl, nogo_isOrthogonal, hfit, _, hm⟩

/-- Some orthogonal adapter fits a nonempty anchor set of two models with equal kernels, yet
misses another input. -/
def AnchorFitMisses : Prop :=
  ∃ (f g : Rep (Fin 2) 2) (S : Set (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ),
    S.Nonempty ∧ (∀ x y, repKernel f x y = repKernel g x y) ∧ IsOrthogonal W ∧
      (∀ s ∈ S, W *ᵥ f s = g s) ∧ ∃ x, W *ᵥ f x ≠ g x

private lemma afm1 {f : Rep (Fin 2) 2}
    (hfit : ∀ s ∈ ({0} : Set (Fin 2)), (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ f s = f s)
    (hm : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ f 1 ≠ f 1) : AnchorFitMisses := by
      (
        unfold AnchorFitMisses
        exact nwA hfit hm
      )

private lemma afm2 : AnchorFitMisses := by exact afm1 (fun s1 hc => nogo_fit _ hc) nogo_miss

private lemma nogo_witness : ∃ (f g : Rep (Fin 2) 2) (S : Set (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ),
    S.Nonempty ∧ (∀ x y, repKernel f x y = repKernel g x y) ∧ IsOrthogonal W ∧
      (∀ s ∈ S, W *ᵥ f s = g s) ∧ ∃ x, W *ᵥ f x ≠ g x := by exact afm2

private lemma nwp {f g : Rep (Fin 2) 2} {S : Set (Fin 2)} {W : Matrix (Fin 2) (Fin 2) ℝ} {x : Fin 2}
    (h : ∀ (f g : Rep (Fin 2) 2) (S : Set (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ),
      S.Nonempty → (∀ x y, repKernel f x y = repKernel g x y) → IsOrthogonal W →
      (∀ s ∈ S, W *ᵥ f s = g s) → ∀ x, W *ᵥ f x = g x)
    (hS : S.Nonempty) (hk : ∀ x y, repKernel f x y = repKernel g x y) (hW : IsOrthogonal W)
    (hf : ∀ s ∈ S, W *ᵥ f s = g s) : W *ᵥ f x = g x := by exact h f g S W hS hk hW hf x

private lemma nwr
    (h : ∀ (f g : Rep (Fin 2) 2) (S : Set (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ),
      S.Nonempty → (∀ x y, repKernel f x y = repKernel g x y) → IsOrthogonal W →
      (∀ s ∈ S, W *ᵥ f s = g s) → ∀ x, W *ᵥ f x = g x)
    (e : ∃ (f g : Rep (Fin 2) 2) (S : Set (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ),
      S.Nonempty ∧ (∀ x y, repKernel f x y = repKernel g x y) ∧ IsOrthogonal W ∧
      (∀ s ∈ S, W *ᵥ f s = g s) ∧ ∃ x, W *ᵥ f x ≠ g x) : False := by
        (
          obtain ⟨f, g, S, W, h1, h2, h3, h4, h5⟩ := e
          obtain ⟨x, h51⟩ := h5
          exact h51 (h f g S W h1 h2 h3 h4 x)
        )

/-- **No-Go.** Without spanning anchors, equal kernels and a perfect orthogonal anchor fit do not
imply transfer. -/
theorem transfer_without_spanning_anchors_nogo :
    ¬ ∀ (f g : Rep (Fin 2) 2) (S : Set (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ),
      S.Nonempty → (∀ x y, repKernel f x y = repKernel g x y) → IsOrthogonal W →
      (∀ s ∈ S, W *ᵥ f s = g s) → ∀ x, W *ᵥ f x = g x := by exact fun h => nwr h nogo_witness

end PlatonicRep.AdapterTransfer
