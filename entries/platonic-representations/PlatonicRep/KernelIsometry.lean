-- SPDX-License-Identifier: MIT
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Kernel alignment, global `O(d)` identifiability and linear CKA

Representations are maps `f : α → (Fin d → ℝ)`, where the input type `α` is arbitrary and possibly
infinite. The module recovers the orthogonal map between two representations with equal
inner-product kernels from `d` spanning anchors, and it proves the range, the similarity invariance
and the failure of `GL_d` invariance of linear centered kernel alignment (CKA).
-/

open Matrix

namespace PlatonicRep.KernelIsometry

/-- A representation of the inputs `α` by `d` real features. -/
abbrev Rep (α : Type*) (d : ℕ) := α → (Fin d → ℝ)

/-- Inner-product kernel induced by a representation. -/
def repKernel {α : Type*} {d : ℕ} (f : Rep α d) (x y : α) : ℝ := f x ⬝ᵥ f y

/-- Squared Euclidean distance induced by a representation. -/
def repDistSq {α : Type*} {d : ℕ} (f : Rep α d) (x y : α) : ℝ :=
  (f x - f y) ⬝ᵥ (f x - f y)

/-- Two-sided orthogonality of a real square matrix. -/
def IsOrthogonal {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ Q * Qᵀ = 1

/-- The matrix whose rows are the features of `n` sample points. -/
def featureMatrix {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α) :
    Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i => f (pts i)

/-- Empirical Gram matrix. -/
def gramMatrix {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => repKernel f (pts i) (pts j)

/-- Double centering `K ↦ H K H` with `H = 1 - (1/n) 11ᵀ`, written entrywise.

Boundary case `n = 0`: the matrix over `Fin 0` has no entries, and `(∑ l, K i l) / n = 0` by
Mathlib's convention for division by zero, so the definition is vacuous there. The CKA theorems
that need a nondegenerate sample assume `0 < n` or a positive Frobenius norm. -/
noncomputable def centerMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    K i j - (∑ l, K i l) / n - (∑ k, K k j) / n + (∑ k, ∑ l, K k l) / (n : ℝ) ^ 2

/-- Frobenius inner product. -/
def frobInner {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, K i j * L i j

/-- Linear centered kernel alignment. It is `0` by convention if a centered matrix vanishes. -/
noncomputable def cka {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobInner (centerMatrix K) (centerMatrix L) /
    √(frobInner (centerMatrix K) (centerMatrix K) * frobInner (centerMatrix L) (centerMatrix L))

/-- Features minus their empirical mean. -/
noncomputable def centeredFeatures {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α) :
    Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i a => f (pts i) a - (∑ l, f (pts l) a) / n

/-! ### Orthogonal and rigid-motion invariance -/

private lemma mat_ext {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (h : ∀ i j, A i j = B i j) : A = B := by exact ext h

private lemma vec_ext {n : ℕ} (u v : Fin n → ℝ) (h : ∀ i, u i = v i) : u = v := by exact funext h

private lemma vec_app {n : ℕ} (u v : Fin n → ℝ) (h : u = v) (i : Fin n) : u i = v i := by exact congrFun ‹_› ‹_›

private lemma cast_ne {n : ℕ} (hn : 0 < n) : (n : ℝ) ≠ 0 := by
  intro h
  aesop (add safe Nat.cast_ne_zero)

private lemma mulVec_dotProduct_mulVec {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1)
    (u v : Fin d → ℝ) : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by simp_all [dotProduct_mulVec, vecMul_mulVec]

/-- An orthogonal matrix preserves the kernel on all of `α`. -/
theorem repKernel_orthogonal_invariant {α : Type*} {d : ℕ} (f : Rep α d)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (x y : α) :
    repKernel (fun x => Q *ᵥ f x) x y = repKernel f x y := by exact mulVec_dotProduct_mulVec Q hQ _ _

private lemma aux_diff {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (b u v : Fin d → ℝ) :
    Q *ᵥ u + b - (Q *ᵥ v + b) = Q *ᵥ (u - v) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      module

private lemma aux_rd {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (w z : Fin d → ℝ) (e : w = Q *ᵥ z) :
    w ⬝ᵥ w = z ⬝ᵥ z := by
      subst e
      apply mulVec_dotProduct_mulVec <;> assumption

private lemma aux_rigid_dot {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (b u v : Fin d → ℝ) :
    (Q *ᵥ u + b - (Q *ᵥ v + b)) ⬝ᵥ (Q *ᵥ u + b - (Q *ᵥ v + b)) = (u - v) ⬝ᵥ (u - v) := by exact aux_rd Q hQ _ _ (aux_diff Q b u v)

/-- A rigid motion preserves all squared distances. -/
theorem repDistSq_rigid_invariant {α : Type*} {d : ℕ} (f : Rep α d)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (b : Fin d → ℝ) (x y : α) :
    repDistSq (fun x => Q *ᵥ f x + b) x y = repDistSq f x y := by exact aux_rigid_dot Q hQ b _ _

private lemma aux_bias_row {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (i : Fin n) :
    ∑ l, (K i l + u i + v l) = ∑ l, K i l + n * u i + ∑ l, v l := by
      have key : ∑ l : Fin n, (K i l + (v l + (-1 * (K i l + u i + v l) + u i))) = (0 : ℝ) := Finset.sum_eq_zero fun l _ => by ring
      have key_sum : ∑ l : Fin n, (K i l + (v l + (-1 * (K i l + u i + v l) + u i))) = ∑ l : Fin n, K i l + (∑ l : Fin n, v l + (-1 * ∑ l : Fin n, (K i l + u i + v l) + (↑n : ℝ) * u i)) := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (by simp))))))
      linear_combination key_sum - key

private lemma aux_bias_col {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (j : Fin n) :
    ∑ k, (K k j + u k + v j) = ∑ k, K k j + ∑ k, u k + n * v j := by
      have key : ∑ k : Fin n, (K k j + (u k + (-1 * (K k j + u k + v j) + v j))) = (0 : ℝ) := Finset.sum_eq_zero fun k _ => by ring
      have key_sum : ∑ k : Fin n, (K k j + (u k + (-1 * (K k j + u k + v j) + v j))) = ∑ k : Fin n, K k j + (∑ k : Fin n, u k + (-1 * ∑ k : Fin n, (K k j + u k + v j) + (↑n : ℝ) * v j)) := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (by simp))))))
      linear_combination key_sum - key

private lemma aux_bias_total {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    ∑ k, ∑ l, (K k l + u k + v l) = ∑ k, ∑ l, K k l + n * ∑ k, u k + n * ∑ l, v l := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, _root_.nsmul_eq_mul, Finset.sum_div, Finset.mul_sum, PlatonicRep.KernelIsometry.centerMatrix]

private lemma aux_bias_algebra (m k u v R C T U V : ℝ) (hm : m ≠ 0) :
    k + u + v - (R + m * u + V) / m - (C + U + m * v) / m + (T + m * U + m * V) / m ^ 2 =
      k - R / m - C / m + T / m ^ 2 := by field_simp <;> ring

private lemma aux_bg0 (x a b c a1 b1 c1 : ℝ) (h1 : a1 = a) (h2 : b1 = b) (h3 : c1 = c) : x - a1 - b1 + c1 = x - a - b + c := by exact by linarith

private lemma aux_dv (a b m : ℝ) (h : a = b) : a / m = b / m := by linear_combination m⁻¹ * h

private lemma aux_bg (x m q R C T R1 C1 T1 : ℝ) (hR : R1 = R) (hC : C1 = C) (hT : T1 = T) :
    x - R1 / m - C1 / m + T1 / q = x - R / m - C / m + T / q := by exact Eq.trans (Eq.trans (congrArg (fun x => x + T1 / q) (congrArg (fun x => x - C1 / m) (congrArg (fun x_1 => x - x_1) (Eq.symm (congrArg (fun x => x / m) (Eq.symm hR)))))) (congrArg (fun x => x + T1 / q) (congrArg (fun x_1 => x - R / m - x_1) (Eq.symm (congrArg (fun x => x / m) (Eq.symm hC)))))) (congrArg (fun x_1 => x - R / m - C / m + x_1) (congrArg (fun x => x / q) hT))

private lemma aux_bias_g2 (x m q Ra Ca Ta R1 C1 T1 z : ℝ) (hR : R1 = Ra) (hC : C1 = Ca) (hT : T1 = Ta)
    (e : x - Ra / m - Ca / m + Ta / q = z) : x - R1 / m - C1 / m + T1 / q = z := by exact Eq.trans (aux_bg x m q Ra Ca Ta R1 C1 T1 hR hC hT) e

private lemma aux_bias_glue (m k u v R C T U V R1 C1 T1 : ℝ) (hm : m ≠ 0) (hR : R1 = R + m * u + V)
    (hC : C1 = C + U + m * v) (hT : T1 = T + m * U + m * V) :
    k + u + v - R1 / m - C1 / m + T1 / m ^ 2 = k - R / m - C / m + T / m ^ 2 := by exact aux_bias_g2 _ m _ _ _ _ R1 C1 T1 _ hR hC hT (aux_bias_algebra m k u v R C T U V hm)

private lemma aux_bias_alg (m k u v R C T U V : ℝ) (hm : m ≠ 0) :
    k + u + v - (R + m * u + V) / m - (C + U + m * v) / m + (T + m * U + m * V) / m ^ 2 =
      k - R / m - C / m + T / m ^ 2 := by field_simp <;> ring

private lemma aux_bias_rc {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (i j : Fin n) (x t : ℝ) :
    x - (∑ l, (K i l + u i + v l)) / n - (∑ k, (K k j + u k + v j)) / n + t =
      x - (∑ l, K i l + n * u i + ∑ l, v l) / n - (∑ k, K k j + ∑ k, u k + n * v j) / n + t := by simp only [aux_bias_row, aux_bias_col]

private lemma aux_tt0 (x a b q : ℝ) (h : a = b) : x + a / q = x + b / q := by linear_combination q⁻¹ * h

private lemma aux_bias_tt {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (x : ℝ) :
    x + (∑ k, ∑ l, (K k l + u k + v l)) / (n : ℝ) ^ 2 =
      x + (∑ k, ∑ l, K k l + n * ∑ k, u k + n * ∑ l, v l) / (n : ℝ) ^ 2 := by rw [aux_bias_total]

private lemma aux_bias_e1 {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (i j : Fin n) :
    K i j + u i + v j - (∑ l, (K i l + u i + v l)) / n - (∑ k, (K k j + u k + v j)) / n
        + (∑ k, ∑ l, (K k l + u k + v l)) / (n : ℝ) ^ 2 =
      K i j + u i + v j - (∑ l, K i l + n * u i + ∑ l, v l) / n - (∑ k, K k j + ∑ k, u k + n * v j) / n
        + (∑ k, ∑ l, K k l + n * ∑ k, u k + n * ∑ l, v l) / (n : ℝ) ^ 2 := by simp only [aux_bias_rc, aux_bias_tt]

private lemma aux_trans4 (x y z : ℝ) (h : x = y) (h' : y = z) : x = z := by exact by linarith

private lemma aux_bias_entry {n : ℕ} (hn : (n : ℝ) ≠ 0) (K : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (i j : Fin n) :
    K i j + u i + v j - (∑ l, (K i l + u i + v l)) / n - (∑ k, (K k j + u k + v j)) / n
        + (∑ k, ∑ l, (K k l + u k + v l)) / (n : ℝ) ^ 2 =
      K i j - (∑ l, K i l) / n - (∑ k, K k j) / n + (∑ k, ∑ l, K k l) / (n : ℝ) ^ 2 := by exact aux_trans4 _ _ _ (aux_bias_e1 K u v i j) (aux_bias_alg _ _ _ _ _ _ _ _ _ hn)

private lemma aux_bias_apply {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (i j : Fin n) :
    centerMatrix (Matrix.of fun i j => K i j + u i + v j) i j = centerMatrix K i j := by exact aux_bias_entry (cast_ne hn) K u v i j

/-- Double centering annihilates additive row and column bias. -/
theorem centerMatrix_add_bias {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) :
    centerMatrix (Matrix.of fun i j => K i j + u i + v j) = centerMatrix K := by exact mat_ext _ _ (aux_bias_apply hn K u v)

private lemma aux_dot_add {d : ℕ} (p q b : Fin d → ℝ) :
    (p + b) ⬝ᵥ (q + b) = p ⬝ᵥ q + p ⬝ᵥ b + (b ⬝ᵥ q + b ⬝ᵥ b) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      module

private lemma aux_add_glue (A p q r t : ℝ) (h : A = p + q + r) (e : p = t) : A = t + q + r := by exact by linarith

private lemma aux_rigid_expand {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (b u v : Fin d → ℝ) :
    (Q *ᵥ u + b) ⬝ᵥ (Q *ᵥ v + b) = u ⬝ᵥ v + (Q *ᵥ u) ⬝ᵥ b + (b ⬝ᵥ (Q *ᵥ v) + b ⬝ᵥ b) := by exact aux_add_glue _ _ _ _ _ (aux_dot_add _ _ b) (mulVec_dotProduct_mulVec Q hQ u v)

private lemma aux_gram_rigid_apply {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (b : Fin d → ℝ) (i j : Fin n) :
    gramMatrix (fun x => Q *ᵥ f x + b) pts i j = (Matrix.of fun i j => gramMatrix f pts i j + (Q *ᵥ f (pts i)) ⬝ᵥ b
        + (b ⬝ᵥ (Q *ᵥ f (pts j)) + b ⬝ᵥ b)) i j := by exact aux_add_glue _ _ _ _ _ (aux_dot_add _ _ b) (mulVec_dotProduct_mulVec Q hQ _ _)

private lemma gramMatrix_rigid {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (b : Fin d → ℝ) :
    gramMatrix (fun x => Q *ᵥ f x + b) pts =
      Matrix.of fun i j => gramMatrix f pts i j + (Q *ᵥ f (pts i)) ⬝ᵥ b
        + (b ⬝ᵥ (Q *ᵥ f (pts j)) + b ⬝ᵥ b) := by exact mat_ext _ _ (aux_gram_rigid_apply f pts Q hQ b)

private lemma aux_center_of_bias {n : ℕ} (hn : 0 < n) (G K : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (h : G = Matrix.of fun i j => K i j + u i + v j) : centerMatrix G = centerMatrix K := by
      subst h
      apply centerMatrix_add_bias <;> assumption

/-- A rigid motion leaves the double-centered Gram matrix unchanged. -/
theorem centerMatrix_gram_rigid_invariant {α : Type*} {n d : ℕ} (hn : 0 < n) (f : Rep α d)
    (pts : Fin n → α) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (b : Fin d → ℝ) :
    centerMatrix (gramMatrix (fun x => Q *ᵥ f x + b) pts) = centerMatrix (gramMatrix f pts) := by
  exact aux_center_of_bias hn _ _ _ _ (gramMatrix_rigid f pts Q hQ b)

/-! ### Global recovery of the orthogonal map from `d` spanning anchors -/

private lemma aux_feat_entry {α : Type*} {d : ℕ} (f g : Rep α d)
    (h : ∀ x y, repKernel f x y = repKernel g x y) (a : Fin d → α) (x : α) (i : Fin d) :
    (featureMatrix f a *ᵥ f x) i = (featureMatrix g a *ᵥ g x) i := by exact h _ x

private lemma featureMatrix_mulVec_eq {α : Type*} {d : ℕ} (f g : Rep α d)
    (h : ∀ x y, repKernel f x y = repKernel g x y) (a : Fin d → α) (x : α) :
    featureMatrix f a *ᵥ f x = featureMatrix g a *ᵥ g x := by
      funext x1
      tauto

private lemma featureMatrix_gram_eq {α : Type*} {d : ℕ} (f g : Rep α d)
    (h : ∀ x y, repKernel f x y = repKernel g x y) (a : Fin d → α) :
    featureMatrix f a * (featureMatrix f a)ᵀ = featureMatrix g a * (featureMatrix g a)ᵀ := by
  ext i j
  tauto

private lemma aux_det_gram {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) : (F * Fᵀ).det = F.det * F.det := by simp (disch := first | assumption | fun_prop | positivity | solve_by_elim (maxDepth := 3))

private lemma aux_det_congr {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (h : A = B) : A.det = B.det := by apply congrArg <;> assumption

private lemma aux_eq3 (x y a b : ℝ) (h1 : x = a) (h2 : y = b) (h : x = y) : a = b := by exact by linarith

private lemma aux_det_sq {d : ℕ} (F G : Matrix (Fin d) (Fin d) ℝ) (h : F * Fᵀ = G * Gᵀ) :
    F.det * F.det = G.det * G.det := by exact aux_eq3 _ _ _ _ (aux_det_gram F) (aux_det_gram G) (aux_det_congr _ _ h)

private lemma aux_ne_sq (x y : ℝ) (h : x * x = y * y) (hx : x ≠ 0) : y ≠ 0 := by
  intro h0
  exact (pow_ne_zero 2 hx) (by linear_combination y * h0 + h)

private lemma aux_unit_sq (x y : ℝ) (h : x * x = y * y) (hx : IsUnit x) : IsUnit y := by aesop (add safe aux_ne_sq)

private lemma isUnit_det_of_gram_eq {d : ℕ} (F G : Matrix (Fin d) (Fin d) ℝ)
    (h : F * Fᵀ = G * Gᵀ) (hF : IsUnit F.det) : IsUnit G.det := by exact aux_unit_sq _ _ (aux_det_sq F G h) hF

private lemma aux_transition {d : ℕ} (F G : Matrix (Fin d) (Fin d) ℝ) :
    (G⁻¹ * F) * (G⁻¹ * F)ᵀ = G⁻¹ * (F * Fᵀ) * (G⁻¹)ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]

private lemma aux_inv_l {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : IsUnit G.det) (B : Matrix (Fin d) (Fin d) ℝ) :
    G⁻¹ * (G * B) = B := by exact nonsing_inv_mul_cancel_left G B hG

private lemma aux_tr_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (h : A = 1) : Aᵀ = 1 := by
  subst h
  exact transpose_one

private lemma aux_inv_mul {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : IsUnit G.det) : G⁻¹ * G = 1 := by exact nonsing_inv_mul G hG

private lemma aux_inv_t {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : IsUnit G.det) : (G⁻¹ * G)ᵀ = 1 := by exact aux_tr_one _ (aux_inv_mul G hG)

private lemma aux_tr_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (h : (A * B)ᵀ = 1) : Bᵀ * Aᵀ = 1 := by aesop (add safe transpose_mul)

private lemma aux_inv_t2 {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : IsUnit G.det) : Gᵀ * (G⁻¹)ᵀ = 1 := by exact aux_tr_mul _ G (aux_inv_t G hG)

private lemma aux_ig {d : ℕ} (X Y C : Matrix (Fin d) (Fin d) ℝ) (h1 : X = Y) (h2 : Y * C = 1) : X * C = 1 := by exact Eq.trans (congrArg (fun x => x * C) h1) h2

private lemma aux_inv_gram {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : IsUnit G.det) :
    G⁻¹ * (G * Gᵀ) * (G⁻¹)ᵀ = 1 := by exact aux_ig _ _ _ (aux_inv_l G hG _) (aux_inv_t2 G hG)

private lemma aux_tmt {d : ℕ} (X Y A B C : Matrix (Fin d) (Fin d) ℝ) (h1 : X = A * B * C) (h : B = Y) (h2 : A * Y * C = 1) : X = 1 := by exact Eq.trans (Eq.trans h1 (congrArg (fun x => x * C) (congrArg (fun x => A * x) h))) h2

private lemma aux_tm2 {d : ℕ} (F G : Matrix (Fin d) (Fin d) ℝ) (h : F * Fᵀ = G * Gᵀ) (e : G⁻¹ * (G * Gᵀ) * (G⁻¹)ᵀ = 1) :
    G⁻¹ * (F * Fᵀ) * (G⁻¹)ᵀ = 1 := by exact Eq.trans (congrFun (congrArg HMul.hMul (congrArg (HMul.hMul G⁻¹) h)) G⁻¹ᵀ) e

private lemma aux_mtr {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) (h1 : X = Y) (h2 : Y = 1) : X = 1 := by exact Eq.trans ‹_› ‹_›

private lemma aux_tB {d : ℕ} (A F : Matrix (Fin d) (Fin d) ℝ) : (A * F) * (A * F)ᵀ = A * (F * Fᵀ) * Aᵀ := by simp only [transpose_mul, Matrix.mul_assoc]

private lemma aux_tA0 {d : ℕ} (A X Y : Matrix (Fin d) (Fin d) ℝ) (h : X = Y) : A * X * Aᵀ = A * Y * Aᵀ := by
  ext i j
  simp [h]

private lemma aux_tA1 {d : ℕ} (A F G : Matrix (Fin d) (Fin d) ℝ) (h : F * Fᵀ = G * Gᵀ) :
    (A * F) * (A * F)ᵀ = A * (G * Gᵀ) * Aᵀ := by
      rw [PlatonicRep.KernelIsometry.aux_tB]
      exact congrFun (congrArg HMul.hMul (congrArg (HMul.hMul A) h)) Aᵀ

private lemma aux_mtrans2 {d : ℕ} (X Y Z : Matrix (Fin d) (Fin d) ℝ) (h : X = Y) (h' : Z = Y) : X = Z := by exact Eq.trans h (Eq.symm h')

private lemma aux_tA {d : ℕ} (A F G : Matrix (Fin d) (Fin d) ℝ) (h : F * Fᵀ = G * Gᵀ) :
    (A * F) * (A * F)ᵀ = (A * G) * (A * G)ᵀ := by exact aux_mtrans2 _ _ _ (aux_tA1 A F G h) (aux_tA1 A G G rfl)

private lemma aux_tC {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (h : X = 1) : X * Xᵀ = 1 := by
  ext i j
  simp [h]

private lemma aux_mtrans {d : ℕ} (X Y Z : Matrix (Fin d) (Fin d) ℝ) (h : X = Y) (h' : Y = Z) : X = Z := by exact Eq.trans h h'

private lemma aux_tD {d : ℕ} (A F G : Matrix (Fin d) (Fin d) ℝ) (hA : A * G = 1) (h : F * Fᵀ = G * Gᵀ) :
    (A * F) * (A * F)ᵀ = 1 := by exact aux_mtrans _ _ _ (aux_tA A F G h) (aux_tC _ hA)

private lemma aux_gi {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : IsUnit G.det) : G⁻¹ * G = 1 := by exact nonsing_inv_mul G hG

private lemma transition_mul_transpose {d : ℕ} (F G : Matrix (Fin d) (Fin d) ℝ)
    (h : F * Fᵀ = G * Gᵀ) (hG : IsUnit G.det) : (G⁻¹ * F) * (G⁻¹ * F)ᵀ = 1 := by exact aux_tD _ F G (aux_gi G hG) h

private lemma aux_left {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (h : P * Pᵀ = 1) : Pᵀ * P = 1 := by exact (mul_eq_one_comm_of_card_eq _ _ _ (by omega)).2 h

private lemma aux_orth_mk {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (h1 : Pᵀ * P = 1) (h2 : P * Pᵀ = 1) : IsOrthogonal P := by
  (
    unfold IsOrthogonal
    exact ⟨h1, h2⟩
  )

private lemma aux_orth_of_right {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (h : P * Pᵀ = 1) : IsOrthogonal P := by
  (
    unfold IsOrthogonal
    exact ⟨aux_left P h, h⟩
  )

private lemma transition_isOrthogonal {d : ℕ} (F G : Matrix (Fin d) (Fin d) ℝ)
    (h : F * Fᵀ = G * Gᵀ) (hG : IsUnit G.det) : IsOrthogonal (G⁻¹ * F) := by exact aux_orth_of_right _ (transition_mul_transpose F G h hG)

private lemma aux_cancel_self {d : ℕ} (F P : Matrix (Fin d) (Fin d) ℝ) (hF : IsUnit F.det) :
    P * Fᵀ * (Fᵀ)⁻¹ = P := by exact mul_nonsing_inv_cancel_right _ P (isUnit_det_transpose F hF)

private lemma aux_cancel_r {d : ℕ} (A B P Q : Matrix (Fin d) (Fin d) ℝ) (h : P * A = Q * A)
    (hP : P * A * B = P) (hQ : Q * A * B = Q) : P = Q := by exact Eq.trans (Eq.trans (Eq.symm hP) (congrArg (fun x => x * B) h)) hQ

private lemma aux_cancel {d : ℕ} (F P Q : Matrix (Fin d) (Fin d) ℝ) (hF : IsUnit F.det)
    (h : P * Fᵀ = Q * Fᵀ) : P = Q := by exact aux_cancel_r _ _ P Q h (aux_cancel_self F P hF) (aux_cancel_self F Q hF)

private lemma aux_anchor_entry {α : Type*} {d : ℕ} (f : Rep α d) (a : Fin d → α)
    (P : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (P * (featureMatrix f a)ᵀ) i j = (P *ᵥ f (a j)) i := by exact transpose_apply _ _ _

private lemma aux_eq4 (x y a b : ℝ) (h1 : x = a) (h2 : y = b) (h : a = b) : x = y := by exact by linarith

private lemma aux_anchor_eq_entry {α : Type*} {d : ℕ} (f : Rep α d) (a : Fin d → α) (P Q : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ i, P *ᵥ f (a i) = Q *ᵥ f (a i)) (i j : Fin d) :
    (P * (featureMatrix f a)ᵀ) i j = (Q * (featureMatrix f a)ᵀ) i j := by exact aux_eq4 _ _ _ _ (aux_anchor_entry f a P i j) (aux_anchor_entry f a Q i j) (vec_app _ _ (h j) i)

private lemma aux_anchor_eq {α : Type*} {d : ℕ} (f : Rep α d) (a : Fin d → α) (P Q : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ i, P *ᵥ f (a i) = Q *ᵥ f (a i)) :
    P * (featureMatrix f a)ᵀ = Q * (featureMatrix f a)ᵀ := by exact mat_ext _ _ (aux_anchor_eq_entry f a P Q h)

private lemma matrix_eq_of_anchors {α : Type*} {d : ℕ} (f : Rep α d) (a : Fin d → α)
    (hF : IsUnit (featureMatrix f a).det) (P Q : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ i, P *ᵥ f (a i) = Q *ᵥ f (a i)) : P = Q := by exact aux_cancel _ P Q hF (aux_anchor_eq f a P Q h)

private lemma aux_inv_vec {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : IsUnit G.det) (v : Fin d → ℝ) :
    G⁻¹ *ᵥ (G *ᵥ v) = v := by aesop (add safe mulVec_mulVec)

private lemma aux_solve_a {d : ℕ} (F H : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    (H * F) *ᵥ u = H *ᵥ (F *ᵥ u) := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mulVec, Matrix.vecMul_vecMulVec, op_smul_eq_smul, Matrix.mulVec_mulVec, Matrix.vecMul_vecMul, Matrix.one_mulVec, Matrix.vecMul_one, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.add_vecMul, Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMulVec_add, Matrix.vecMulVec_sub, Matrix.add_vecMulVec, Matrix.sub_vecMulVec, ← Matrix.dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]

private lemma aux_sv {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (t w z v : Fin d → ℝ) (h1 : t = H *ᵥ w) (h2 : w = z)
    (h3 : H *ᵥ z = v) : v = t := by exact Eq.trans (Eq.trans (Eq.symm h3) (congrArg (fun x => H *ᵥ x) (Eq.symm h2))) (Eq.symm h1)

private lemma aux_solve {d : ℕ} (F G : Matrix (Fin d) (Fin d) ℝ) (hG : IsUnit G.det) (u v : Fin d → ℝ)
    (h : F *ᵥ u = G *ᵥ v) : v = (G⁻¹ * F) *ᵥ u := by exact aux_sv _ _ _ _ v (aux_solve_a F _ u) h (aux_inv_vec G hG v)

private lemma aux_g_unit {α : Type*} {d : ℕ} (f g : Rep α d)
    (h : ∀ x y, repKernel f x y = repKernel g x y) (a : Fin d → α)
    (hF : IsUnit (featureMatrix f a).det) : IsUnit (featureMatrix g a).det := by exact isUnit_det_of_gram_eq _ _ (featureMatrix_gram_eq f g h a) hF

private lemma aux_trans_orth {α : Type*} {d : ℕ} (f g : Rep α d)
    (h : ∀ x y, repKernel f x y = repKernel g x y) (a : Fin d → α)
    (hF : IsUnit (featureMatrix f a).det) : IsOrthogonal ((featureMatrix g a)⁻¹ * featureMatrix f a) := by exact transition_isOrthogonal _ _ (featureMatrix_gram_eq f g h a) (aux_g_unit f g h a hF)

private lemma aux_trans_map {α : Type*} {d : ℕ} (f g : Rep α d)
    (h : ∀ x y, repKernel f x y = repKernel g x y) (a : Fin d → α)
    (hF : IsUnit (featureMatrix f a).det) (x : α) : g x = ((featureMatrix g a)⁻¹ * featureMatrix f a) *ᵥ f x := by exact aux_solve _ _ (aux_g_unit f g h a hF) _ _ (featureMatrix_mulVec_eq f g h a x)

private lemma aux_ex_mk {α : Type*} {d : ℕ} (f g : Rep α d) (Q : Matrix (Fin d) (Fin d) ℝ) (h1 : IsOrthogonal Q)
    (h2 : ∀ x, g x = Q *ᵥ f x) : ∃ Q : Matrix (Fin d) (Fin d) ℝ, IsOrthogonal Q ∧ ∀ x, g x = Q *ᵥ f x := by exact ⟨Q, h1, h2⟩

private lemma exists_orthogonal_of_kernel_eq {α : Type*} {d : ℕ} (f g : Rep α d)
    (h : ∀ x y, repKernel f x y = repKernel g x y) (a : Fin d → α)
    (hF : IsUnit (featureMatrix f a).det) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ, IsOrthogonal Q ∧ ∀ x, g x = Q *ᵥ f x := by exact ⟨_, aux_trans_orth f g h a hF, aux_trans_map f g h a hF⟩

private lemma aux_two_maps1 {α : Type*} {d : ℕ} (f g : Rep α d) (P Q : Matrix (Fin d) (Fin d) ℝ)
    (hP : ∀ x, g x = P *ᵥ f x) (hQ : ∀ x, g x = Q *ᵥ f x) (x : α) : P *ᵥ f x = Q *ᵥ f x := by exact Eq.trans (hP x).symm (hQ x)

private lemma aux_two_maps {α : Type*} {d : ℕ} (f g : Rep α d) (a : Fin d → α) (P Q : Matrix (Fin d) (Fin d) ℝ)
    (hP : ∀ x, g x = P *ᵥ f x) (hQ : ∀ x, g x = Q *ᵥ f x) : ∀ i, P *ᵥ f (a i) = Q *ᵥ f (a i) := by
      (
        intro i
        exact PlatonicRep.KernelIsometry.aux_two_maps1 f g P Q hP hQ _
      )

private lemma aux_unique {α : Type*} {d : ℕ} (f g : Rep α d) (a : Fin d → α)
    (hF : IsUnit (featureMatrix f a).det) (P Q : Matrix (Fin d) (Fin d) ℝ)
    (hP : ∀ x, g x = P *ᵥ f x) (hQ : ∀ x, g x = Q *ᵥ f x) : P = Q := by exact matrix_eq_of_anchors f a hF P Q (aux_two_maps f g a P Q hP hQ)

private lemma aux_exu0 {β : Type*} (A B : β → Prop) (hu : ∀ P Q, B P → B Q → P = Q) :
    ∀ P Q, (A P ∧ B P) → (A Q ∧ B Q) → P = Q := by
      (
        intro P Q a a1
        exact hu P Q a.2 a1.2
      )

private lemma aux_exg {β : Type*} (p : β → Prop) (h : ∃ Q, p Q) (hu : ∀ P Q, p P → p Q → P = Q) : ∃! Q, p Q := by exact existsUnique_of_exists_of_unique ‹_› ‹_›

private lemma aux_exu {β : Type*} (A B : β → Prop) (h : ∃ Q, A Q ∧ B Q) (hu : ∀ P Q, B P → B Q → P = Q) :
    ∃! Q, A Q ∧ B Q := by
      (
        obtain ⟨Q, h1, h2⟩ := h
        exact PlatonicRep.KernelIsometry.aux_exg _ ⟨Q, h1, h2⟩ (PlatonicRep.KernelIsometry.aux_exu0 A B hu)
      )

/-- **Global `O(d)` identifiability.** Equal kernels and `d` spanning anchors determine a unique
orthogonal matrix that maps `f` to `g` on the entire input universe. -/
theorem platonic_identifiability {α : Type*} {d : ℕ} (f g : Rep α d)
    (h : ∀ x y, repKernel f x y = repKernel g x y) (a : Fin d → α)
    (hF : IsUnit (featureMatrix f a).det) :
    ∃! Q : Matrix (Fin d) (Fin d) ℝ, IsOrthogonal Q ∧ ∀ x, g x = Q *ᵥ f x := by exact aux_exu _ _ ⟨_, aux_trans_orth f g h a hF, aux_trans_map f g h a hF⟩ (aux_unique f g a hF)

/-! ### Algebra of centering and CKA -/

private lemma aux_total_transpose {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    ∑ k, ∑ l, K l k = ∑ k, ∑ l, K k l := by exact Finset.sum_comm

private lemma aux_center_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    centerMatrix K i j = K i j - (∑ l, K i l) / n - (∑ k, K k j) / n
      + (∑ k, ∑ l, K k l) / (n : ℝ) ^ 2 := by exact transpose_apply _ i j

private lemma aux_ct1 {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    centerMatrix Kᵀ i j = K j i - (∑ l, K l i) / n - (∑ k, K j k) / n + (∑ k, ∑ l, K l k) / (n : ℝ) ^ 2 := by exact aux_center_apply _ i j

private lemma aux_ct_glue (x a r c t w n q : ℝ) (h : x = a - r / n - c / n + t / q) (e : w = t) :
    x = a - c / n - r / n + w / q := by exact Eq.trans (Eq.trans h (show a - r / n - c / n + t / q = a - c / n - r / n + t / q from by ring)) (congrArg (fun x => a - c / n - r / n + x) (congrArg (fun x => x / q) (Eq.symm e)))

private lemma aux_ct2 {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    centerMatrix K j i = K j i - (∑ l, K l i) / n - (∑ k, K j k) / n + (∑ k, ∑ l, K l k) / (n : ℝ) ^ 2 := by exact aux_ct_glue _ _ _ _ _ _ _ _ (aux_center_apply K j i) (aux_total_transpose K)

private lemma aux_center_transpose_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    centerMatrix Kᵀ i j = centerMatrix K j i := by exact aux_ct_glue _ _ _ _ _ _ _ _ (aux_ct1 K i j) (aux_total_transpose _)

private lemma aux_tra {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) (i j : Fin n) (h : x = A j i) : Aᵀ i j = x := by exact Eq.symm ‹_›

private lemma aux_ct3 {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (centerMatrix K)ᵀ i j = centerMatrix Kᵀ i j := by exact aux_tra _ _ i j (aux_center_transpose_apply K i j)

/-- Centering commutes with transposition. -/
theorem centerMatrix_transpose {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    (centerMatrix K)ᵀ = centerMatrix Kᵀ := by exact mat_ext _ _ (aux_ct3 K)

private lemma aux_sym {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (h : (centerMatrix K)ᵀ = centerMatrix Kᵀ) (hK : Kᵀ = K) :
    (centerMatrix K)ᵀ = centerMatrix K := by exact Eq.trans h (congrArg (fun x => centerMatrix x) hK)

/-- Centering a symmetric matrix gives a symmetric matrix. -/
theorem centerMatrix_isSymm {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.IsSymm) :
    (centerMatrix K).IsSymm := by
      apply aux_sym
      · apply centerMatrix_transpose
      · aesop (add safe aux_sym)

private lemma aux_row_sum {n : ℕ} (a c : Fin n → ℝ) (r t m : ℝ) :
    ∑ j, (a j - r - c j / m + t) = ∑ j, a j - n * r - (∑ j, c j) / m + n * t := by
      have key : ∑ j : Fin n, (a j + (-(1 / m) * c j + (-1 * (a j - r - c j / m + t) + (-r + t)))) = (0 : ℝ) := Finset.sum_eq_zero fun j _ => by ring
      have key_sum : ∑ j : Fin n, (a j + (-(1 / m) * c j + (-1 * (a j - r - c j / m + t) + (-r + t)))) = ∑ j : Fin n, a j + (-(1 / m) * ∑ j : Fin n, c j + (-1 * ∑ j : Fin n, (a j - r - c j / m + t) + ((↑n : ℝ) * -r + (↑n : ℝ) * t))) := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (by simp) (by simp))))))))
      linear_combination key_sum - key

private lemma aux_center_row {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, centerMatrix K i j = ∑ j, K i j - n * ((∑ l, K i l) / n) - (∑ j, ∑ k, K k j) / n
      + n * ((∑ k, ∑ l, K k l) / (n : ℝ) ^ 2) := by exact aux_row_sum _ _ _ _ _

private lemma aux_center_algebra (m R T : ℝ) (hm : m ≠ 0) :
    R - m * (R / m) - T / m + m * (T / m ^ 2) = 0 := by field_simp <;> ring

private lemma aux_rz_glue (m R T W : ℝ) (hm : m ≠ 0) (e : W = T) :
    R - m * (R / m) - W / m + m * (T / m ^ 2) = 0 := by linear_combination -m⁻¹ * e + (m⁻¹ * T - R) * mul_inv_cancel₀ (show m ≠ 0 from hm)

private lemma aux_row_zero {n : ℕ} (hn : (n : ℝ) ≠ 0) (K : Matrix (Fin n) (Fin n) ℝ) (R : ℝ) :
    R - n * (R / n) - (∑ j, ∑ k, K k j) / n + n * ((∑ k, ∑ l, K k l) / (n : ℝ) ^ 2) = 0 := by exact aux_rz_glue _ R _ _ hn (aux_total_transpose K)

private lemma aux_tr0 (x y : ℝ) (h : x = y) (h0 : y = 0) : x = 0 := by exact Eq.trans ‹_› ‹_›

private lemma aux_row_zero1 {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (R : ℝ) :
    R - n * (R / n) - (∑ j, ∑ k, K k j) / n + n * ((∑ k, ∑ l, K k l) / (n : ℝ) ^ 2) = 0 := by exact aux_row_zero (cast_ne hn) K R

private lemma centerMatrix_row_sum {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, centerMatrix K i j = 0 := by exact aux_tr0 _ _ (aux_center_row K i) (aux_row_zero1 hn K _)

private lemma aux_col1 {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∑ i, centerMatrix K i j = ∑ i, centerMatrix Kᵀ j i := by simp [aux_center_transpose_apply]

private lemma centerMatrix_col_sum {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∑ i, centerMatrix K i j = 0 := by exact aux_tr0 _ _ (aux_col1 K j) (centerMatrix_row_sum hn _ j)

private lemma aux_tot0 {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ l, K i l = 0) : ∑ k, ∑ l, K k l = 0 := by exact Finset.sum_eq_zero fun x a => hr x

private lemma aux_cf_glue (x a r c t m q : ℝ) (h : x = a - r / m - c / m + t / q) (h1 : r = 0) (h2 : c = 0) (h3 : t = 0) : x = a := by linear_combination h + -1 * m⁻¹ * h1 + -1 * m⁻¹ * h2 + q⁻¹ * h3

private lemma aux_center_fix_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ l, K i l = 0)
    (hc : ∀ j, ∑ k, K k j = 0) (i j : Fin n) : centerMatrix K i j = K i j := by exact aux_cf_glue _ _ _ _ _ _ _ (aux_center_apply K i j) (hr i) (hc j) (aux_tot0 K hr)

private lemma aux_center_fix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, ∑ l, K i l = 0)
    (hc : ∀ j, ∑ k, K k j = 0) : centerMatrix K = K := by exact mat_ext _ K (aux_center_fix_apply K hr hc)

/-- Centering is idempotent. -/
theorem centerMatrix_idempotent {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) :
    centerMatrix (centerMatrix K) = centerMatrix K := by exact aux_center_fix _ (centerMatrix_row_sum hn K) (centerMatrix_col_sum hn K)

private lemma aux_frob_prod {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) :
    frobInner K L = ∑ p : Fin n × Fin n, K p.1 p.2 * L p.1 p.2 := by simp only [frobInner, Fintype.sum_prod_type]

private lemma aux_frob_prod_sq {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : frobInner K K = ∑ p : Fin n × Fin n, (K p.1 p.2) ^ 2 := by simp only [aux_frob_prod, sq]

private lemma aux_cs {ι : Type*} [Fintype ι] (f g : ι → ℝ) (x y z : ℝ) (hx : x = ∑ p, f p * g p)
    (hy : y = ∑ p, f p ^ 2) (hz : z = ∑ p, g p ^ 2) : x ^ 2 ≤ y * z := by
      subst hx
      subst hy
      subst hz
      apply Finset.sum_mul_sq_le_sq_mul_sq

private lemma aux_cs2 {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) (x y z : ℝ) (hx : x = ∑ p : Fin n × Fin n, K p.1 p.2 * L p.1 p.2)
    (hy : y = ∑ p : Fin n × Fin n, (K p.1 p.2) ^ 2) (hz : z = ∑ p : Fin n × Fin n, (L p.1 p.2) ^ 2) :
    x ^ 2 ≤ y * z := by
      subst hx
      subst hy
      subst hz
      apply Finset.sum_mul_sq_le_sq_mul_sq

/-- Cauchy-Schwarz for the Frobenius inner product. -/
theorem frobInner_sq_le {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) :
    (frobInner K L) ^ 2 ≤ frobInner K K * frobInner L L := by exact aux_cs2 K L _ _ _ (aux_frob_prod K L) (aux_frob_prod_sq K) (aux_frob_prod_sq L)

private lemma aux_frob_self {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : frobInner K K = ∑ i, ∑ j, (K i j) ^ 2 := by
  (
    unfold frobInner
    ring
  )

private lemma frobInner_self_nonneg {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobInner K K := by
  rw [aux_frob_self] <;> positivity

private lemma aux_abs_eq (x y : ℝ) : |x / √y| = |x| / √y := by simp only [abs_div, abs_of_nonneg, Real.sqrt_nonneg]

private lemma aux_abs_ratio (x y : ℝ) (h : x ^ 2 ≤ y) : |x / √y| ≤ 1 := by
  rw [aux_abs_eq]
  exact div_le_one_of_le₀ (Real.abs_le_sqrt h) (Real.sqrt_nonneg y)

/-- CKA lies in `[-1, 1]` for arbitrary square matrices. -/
theorem abs_cka_le_one {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) : |cka K L| ≤ 1 := by exact aux_abs_ratio _ _ (frobInner_sq_le _ _)

private lemma aux_gram_apply {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α) (i j : Fin n) :
    gramMatrix f pts i j = ∑ a, f (pts i) a * f (pts j) a := by aesop (add safe gramMatrix)

private lemma aux_row_gen {n d : ℕ} (x : Fin d → ℝ) (Y : Fin n → Fin d → ℝ) :
    ∑ l, ∑ a, x a * Y l a = ∑ a, x a * ∑ l, Y l a := by
      have key_swap1 : ∑ l : Fin n, ∑ a : Fin d, x a * Y l a = ∑ a : Fin d, ∑ i : Fin n, x a * Y i a := Finset.sum_comm
      have key : ∑ a : Fin d, (x a * ∑ l : Fin n, Y l a + -1 * ∑ i : Fin n, x a * Y i a) = (0 : ℝ) := Finset.sum_eq_zero fun a ha => by have key : ∑ l : Fin n, (-x a * Y l a + x a * Y l a) = (0 : ℝ) := Finset.sum_eq_zero (fun l _ => by ring); have key_sum : ∑ l : Fin n, (-x a * Y l a + x a * Y l a) = -x a * ∑ l : Fin n, Y l a + ∑ i : Fin n, x a * Y i a := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm rfl); linear_combination key_sum - key
      have key_sum : ∑ a : Fin d, (x a * ∑ l : Fin n, Y l a + -1 * ∑ i : Fin n, x a * Y i a) = ∑ a : Fin d, x a * ∑ l : Fin n, Y l a + -1 * ∑ a : Fin d, ∑ i : Fin n, x a * Y i a := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.mul_sum _ _ _).symm)
      linear_combination 1 * key_swap1 + key_sum - key

private lemma aux_col_gen {n d : ℕ} (x : Fin d → ℝ) (Y : Fin n → Fin d → ℝ) :
    ∑ l, ∑ a, Y l a * x a = ∑ a, (∑ l, Y l a) * x a := by
      have key_swap1 : ∑ l : Fin n, ∑ a : Fin d, Y l a * x a = ∑ a : Fin d, ∑ i : Fin n, Y i a * x a := Finset.sum_comm
      have key : ∑ a : Fin d, ((∑ l : Fin n, Y l a) * x a + -1 * ∑ i : Fin n, Y i a * x a) = (0 : ℝ) := Finset.sum_eq_zero fun a ha => by have key : ∑ l : Fin n, (-x a * Y l a + Y l a * x a) = (0 : ℝ) := Finset.sum_eq_zero (fun l _ => by ring); have key_sum : ∑ l : Fin n, (-x a * Y l a + Y l a * x a) = -x a * ∑ l : Fin n, Y l a + ∑ i : Fin n, Y i a * x a := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm rfl); linear_combination key_sum - key
      have key_sum : ∑ a : Fin d, ((∑ l : Fin n, Y l a) * x a + -1 * ∑ i : Fin n, Y i a * x a) = ∑ a : Fin d, (∑ l : Fin n, Y l a) * x a + -1 * ∑ a : Fin d, ∑ i : Fin n, Y i a * x a := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.mul_sum _ _ _).symm)
      linear_combination 1 * key_swap1 + key_sum - key

private lemma aux_sum_congr0 {d : ℕ} (F H : Fin d → ℝ) (h : ∀ a, F a = H a) : ∑ a, F a = ∑ a, H a := by exact Finset.sum_congr rfl fun x a => h x

private lemma aux_tg0 {n d : ℕ} (Y : Fin n → Fin d → ℝ) (k : Fin n) :
    ∑ l, ∑ a, Y k a * Y l a = ∑ a, Y k a * ∑ l, Y l a := by exact aux_row_gen _ Y

private lemma aux_tg1 {n d : ℕ} (Y : Fin n → Fin d → ℝ) :
    ∑ k, ∑ l, ∑ a, Y k a * Y l a = ∑ k, ∑ a, Y k a * ∑ l, Y l a := by exact aux_sum_congr0 _ _ (aux_tg0 Y)

private lemma aux_tg2 {n d : ℕ} (Y : Fin n → Fin d → ℝ) :
    ∑ k, ∑ a, Y k a * ∑ l, Y l a = ∑ a, (∑ l, Y l a) * (∑ l, Y l a) := by exact aux_col_gen _ Y

private lemma aux_total_gen {n d : ℕ} (Y : Fin n → Fin d → ℝ) :
    ∑ k, ∑ l, ∑ a, Y k a * Y l a = ∑ a, (∑ l, Y l a) * (∑ l, Y l a) := by exact Eq.trans (aux_tg1 Y) (aux_tg2 Y)

private lemma aux_gram_row {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α) (i : Fin n) :
    ∑ l, gramMatrix f pts i l = ∑ a, f (pts i) a * (∑ l, f (pts l) a) := by exact aux_row_gen _ _

private lemma aux_gram_col {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α) (j : Fin n) :
    ∑ k, gramMatrix f pts k j = ∑ a, (∑ l, f (pts l) a) * f (pts j) a := by exact aux_col_gen _ _

private lemma aux_gram_total {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α) :
    ∑ k, ∑ l, gramMatrix f pts k l = ∑ a, (∑ l, f (pts l) a) * (∑ l, f (pts l) a) := by exact aux_total_gen _

private lemma aux_cd_term (x y A m : ℝ) : (x - A / m) * (y - A / m) = x * y - x * A / m - A * y / m + A * A / m ^ 2 := by field_simp <;> ring

private lemma aux_cd_s1 {d : ℕ} (p q r s : Fin d → ℝ) :
    ∑ a, (p a - q a - r a + s a) = ∑ a, p a - ∑ a, q a - ∑ a, r a + ∑ a, s a := by
      have key : ∑ a : Fin d, (p a + (-1 * q a + (-1 * r a + (s a + -1 * (p a - q a - r a + s a))))) = (0 : ℝ) := Finset.sum_eq_zero fun a _ => by ring
      have key_sum : ∑ a : Fin d, (p a + (-1 * q a + (-1 * r a + (s a + -1 * (p a - q a - r a + s a))))) = ∑ a : Fin d, p a + (-1 * ∑ a : Fin d, q a + (-1 * ∑ a : Fin d, r a + (∑ a : Fin d, s a + -1 * ∑ a : Fin d, (p a - q a - r a + s a)))) := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.mul_sum _ _ _).symm)))))))
      linear_combination key_sum - key

private lemma aux_sdiv {d : ℕ} (q : Fin d → ℝ) (m : ℝ) : ∑ a, q a / m = (∑ a, q a) / m := by
  have key : ∑ a : Fin d, (1 / m * q a + -1 * (q a / m)) = (0 : ℝ) := Finset.sum_eq_zero fun a _ => by ring
  have key_sum : ∑ a : Fin d, (1 / m * q a + -1 * (q a / m)) = 1 / m * ∑ a : Fin d, q a + -1 * ∑ a : Fin d, q a / m := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)
  linear_combination key_sum - key

private lemma aux_lin4 (x p b c e u v w : ℝ) (h : x = p - b - c + e) (h1 : b = u) (h2 : c = v) (h3 : e = w) : x = p - u - v + w := by exact by linarith

private lemma aux_cd_sum {d : ℕ} (p q r s : Fin d → ℝ) (m k : ℝ) :
    ∑ a, (p a - q a / m - r a / m + s a / k) = ∑ a, p a - (∑ a, q a) / m - (∑ a, r a) / m + (∑ a, s a) / k := by exact aux_lin4 _ _ _ _ _ _ _ _ (aux_cd_s1 p _ _ _) (aux_sdiv q m) (aux_sdiv r m) (aux_sdiv s k)

private lemma aux_sum_congr {d : ℕ} (F H : Fin d → ℝ) (h : ∀ a, F a = H a) : ∑ a, F a = ∑ a, H a := by exact Finset.sum_congr rfl fun x a => h x

private lemma aux_cd_all {d : ℕ} (x y A : Fin d → ℝ) (m : ℝ) :
    ∑ a, (x a - A a / m) * (y a - A a / m) = ∑ a, (x a * y a - x a * A a / m - A a * y a / m + A a * A a / m ^ 2) := by exact aux_sum_congr _ _ fun a => aux_cd_term _ _ _ m

private lemma aux_centered_dot {d : ℕ} (x y A : Fin d → ℝ) (m : ℝ) :
    ∑ a, (x a - A a / m) * (y a - A a / m) =
      ∑ a, x a * y a - (∑ a, x a * A a) / m - (∑ a, A a * y a) / m + (∑ a, A a * A a) / m ^ 2 := by
        have key : ∑ a : Fin d, (x a * y a + (-(1 / m) * (x a * A a) + (-(1 / m) * (A a * y a) + (1 / m ^ 2 * (A a * A a) + -1 * ((x a - A a / m) * (y a - A a / m)))))) = (0 : ℝ) := Finset.sum_eq_zero fun a _ => by ring
        have key_sum : ∑ a : Fin d, (x a * y a + (-(1 / m) * (x a * A a) + (-(1 / m) * (A a * y a) + (1 / m ^ 2 * (A a * A a) + -1 * ((x a - A a / m) * (y a - A a / m)))))) = ∑ a : Fin d, x a * y a + (-(1 / m) * ∑ a : Fin d, x a * A a + (-(1 / m) * ∑ a : Fin d, A a * y a + (1 / m ^ 2 * ∑ a : Fin d, A a * A a + -1 * ∑ a : Fin d, (x a - A a / m) * (y a - A a / m)))) := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)))))))
        linear_combination key_sum - key

private lemma aux_cf_entry {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α) (i j : Fin n) :
    (centeredFeatures f pts * (centeredFeatures f pts)ᵀ) i j =
      ∑ a, (f (pts i) a - (∑ l, f (pts l) a) / n) * (f (pts j) a - (∑ l, f (pts l) a) / n) := by exact Matrix.mul_apply

private lemma aux_cgl (x k r c t k1 r1 c1 t1 m q : ℝ) (h : x = k1 - r1 / m - c1 / m + t1 / q)
    (h0 : k1 = k) (h1 : r1 = r) (h2 : c1 = c) (h3 : t1 = t) : x = k - r / m - c / m + t / q := by exact Eq.trans (Eq.trans (Eq.trans (Eq.trans h (congrArg (fun x => x + t1 / q) (congrArg (fun x => x - c1 / m) (congrArg (fun x => x - r1 / m) h0)))) (congrArg (fun x => x + t1 / q) (congrArg (fun x => x - c1 / m) (congrArg (fun x => k - x) (Eq.symm (congrArg (fun x => x / m) (Eq.symm h1))))))) (congrArg (fun x => k - r / m - c1 / m + x) (congrArg (fun x => x / q) h3))) (congrArg (fun x => x + t / q) (congrArg (fun x => k - r / m - x) (Eq.symm (congrArg (fun x => x / m) (Eq.symm h2)))))

private lemma aux_cg_left {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α) (i j : Fin n) :
    centerMatrix (gramMatrix f pts) i j = ∑ a, f (pts i) a * f (pts j) a
      - (∑ a, f (pts i) a * (∑ l, f (pts l) a)) / n - (∑ a, (∑ l, f (pts l) a) * f (pts j) a) / n
      + (∑ a, (∑ l, f (pts l) a) * (∑ l, f (pts l) a)) / (n : ℝ) ^ 2 := by exact aux_cgl _ _ _ _ _ _ _ _ _ _ _ (aux_center_apply _ i j) (aux_gram_apply f pts i j) (aux_gram_row f pts i) (aux_gram_col f pts j) (aux_gram_total f pts)

private lemma aux_eq6 (x y a b : ℝ) (h1 : x = a) (h2 : y = b) (h : b = a) : x = y := by exact by linarith

private lemma aux_cg_apply {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α) (i j : Fin n) :
    centerMatrix (gramMatrix f pts) i j = (centeredFeatures f pts * (centeredFeatures f pts)ᵀ) i j := by exact aux_eq6 _ _ _ _ (aux_cg_left f pts i j) (aux_cf_entry f pts i j) (aux_centered_dot _ _ _ _)

private lemma centerMatrix_gram_eq {α : Type*} {n d : ℕ} (hn : 0 < n) (f : Rep α d) (pts : Fin n → α) :
    centerMatrix (gramMatrix f pts) =
      centeredFeatures f pts * (centeredFeatures f pts)ᵀ := by exact mat_ext _ _ (aux_cg_apply f pts)

private lemma aux_swap_inner {n d : ℕ} (G : Fin n → Fin n → Fin d → ℝ) :
    ∑ i, ∑ j, ∑ a, G i j a = ∑ i, ∑ a, ∑ j, G i j a := by exact Finset.sum_congr rfl fun x a => Finset.sum_comm

private lemma aux_sum3b {n d : ℕ} (G : Fin n → Fin n → Fin d → ℝ) :
    ∑ i, ∑ a, ∑ j, G i j a = ∑ a, ∑ i, ∑ j, G i j a := by exact Finset.sum_comm

private lemma aux_sum3 {n d : ℕ} (G : Fin n → Fin n → Fin d → ℝ) :
    ∑ i, ∑ j, ∑ a, G i j a = ∑ a, ∑ i, ∑ j, G i j a := by exact Eq.trans (aux_swap_inner G) (aux_sum3b G)

private lemma aux_sum4a {n d e : ℕ} (G : Fin n → Fin n → Fin d → Fin e → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, G i j a b = ∑ a, ∑ i, ∑ j, ∑ b, G i j a b := by exact aux_sum3 _

private lemma aux_sum4c {n d e : ℕ} (G : Fin n → Fin n → Fin d → Fin e → ℝ) (a : Fin d) :
    ∑ i, ∑ j, ∑ b, G i j a b = ∑ b, ∑ i, ∑ j, G i j a b := by exact aux_sum3 _

private lemma aux_sum4b {n d e : ℕ} (G : Fin n → Fin n → Fin d → Fin e → ℝ) :
    ∑ a, ∑ i, ∑ j, ∑ b, G i j a b = ∑ a, ∑ b, ∑ i, ∑ j, G i j a b := by exact aux_sum_congr _ _ (aux_sum4c G)

private lemma aux_sum4 {n d e : ℕ} (G : Fin n → Fin n → Fin d → Fin e → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, G i j a b = ∑ a, ∑ b, ∑ i, ∑ j, G i j a b := by exact Eq.trans (aux_sum4a G) (aux_sum4b G)

private lemma aux_entry_expand {n d e : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin e) ℝ) (i j : Fin n) :
    (X * Xᵀ) i j * (Y * Yᵀ) i j = ∑ a, ∑ b, (X i a * X j a) * (Y i b * Y j b) := by simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul_sum]

private lemma aux_ss_congr {d e : ℕ} (F H : Fin d → Fin e → ℝ) (h : ∀ i j, F i j = H i j) :
    ∑ i, ∑ j, F i j = ∑ i, ∑ j, H i j := by exact Finset.sum_congr rfl fun x a => Finset.sum_congr rfl fun x1 a1 => h x x1

private lemma aux_frob_expand {n d e : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin e) ℝ) :
    frobInner (X * Xᵀ) (Y * Yᵀ) =
      ∑ i, ∑ j, ∑ a, ∑ b, (X i a * X j a) * (Y i b * Y j b) := by exact aux_ss_congr _ _ (aux_entry_expand X Y)

private lemma aux_sq_e1 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i, x i * y i) ^ 2 = ∑ i, ∑ j, (x i * y i) * (x j * y j) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, Finset.card_univ, Fintype.card_fin]
      ring

private lemma aux_sq_e2 {n : ℕ} (x y : Fin n → ℝ) :
    ∑ i, ∑ j, (x i * y i) * (x j * y j) = ∑ i, ∑ j, (x i * x j) * (y i * y j) := by exact aux_ss_congr _ _ fun i j => by linarith

private lemma aux_sq_entry {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i, x i * y i) ^ 2 = ∑ i, ∑ j, (x i * x j) * (y i * y j) := by exact Eq.trans (aux_sq_e1 x y) (aux_sq_e2 x y)

private lemma aux_sq_pt {n d e : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin e) ℝ) (a : Fin d) (b : Fin e) :
    (∑ i, X i a * Y i b) ^ 2 = ∑ i, ∑ j, (X i a * X j a) * (Y i b * Y j b) := by exact aux_sq_entry _ _

private lemma aux_sq_expand {n d e : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin e) ℝ) :
    ∑ a, ∑ b, (∑ i, X i a * Y i b) ^ 2 =
      ∑ a, ∑ b, ∑ i, ∑ j, (X i a * X j a) * (Y i b * Y j b) := by simp only [PlatonicRep.KernelIsometry.aux_ss_congr, PlatonicRep.KernelIsometry.aux_sq_pt]

private lemma aux_eq5 (x a b y : ℝ) (h1 : x = a) (h2 : a = b) (h3 : y = b) : x = y := by exact by linarith

private lemma aux_sum4XY {n d e : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin e) ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, (X i a * X j a) * (Y i b * Y j b) =
      ∑ a, ∑ b, ∑ i, ∑ j, (X i a * X j a) * (Y i b * Y j b) := by exact aux_sum4 _

private lemma aux_eqsum (x y z : ℝ) (h : x = y) (h' : y = z) : x = z := by exact by linarith

private lemma aux_fgs1 {n d e : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin e) ℝ) :
    frobInner (X * Xᵀ) (Y * Yᵀ) = ∑ a, ∑ b, ∑ i, ∑ j, (X i a * X j a) * (Y i b * Y j b) := by exact aux_eqsum _ _ _ (aux_frob_expand X Y) (aux_sum4XY X Y)

private lemma aux_trans5 (x y z : ℝ) (h : x = y) (h' : z = y) : x = z := by exact Eq.trans h (Eq.symm h')

private lemma frobInner_gram_eq_sum_sq {n d e : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin e) ℝ) :
    frobInner (X * Xᵀ) (Y * Yᵀ) = ∑ a, ∑ b, (∑ i, X i a * Y i b) ^ 2 := by exact aux_trans5 _ _ _ (aux_fgs1 X Y) (aux_sq_expand X Y)

private lemma aux_sumsq_nonneg {d e : ℕ} (F : Fin d → Fin e → ℝ) : 0 ≤ ∑ a, ∑ b, (F a b) ^ 2 := by exact Finset.sum_nonneg fun a _ => by exact Finset.sum_nonneg fun b _ => by positivity

private lemma aux_fgn {n d e : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin e) ℝ) :
    0 ≤ frobInner (X * Xᵀ) (Y * Yᵀ) := by
      rw [frobInner_gram_eq_sum_sq]
      apply aux_sumsq_nonneg

private lemma aux_fgn2 {n d e : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin e) ℝ)
    (h1 : A = X * Xᵀ) (h2 : B = Y * Yᵀ) : 0 ≤ frobInner A B := by
      subst h1
      subst h2
      apply aux_fgn

/-- Centered Gram matrices have nonnegative Frobenius inner product. -/
theorem frobInner_center_gram_nonneg {α β : Type*} {n d e : ℕ} (hn : 0 < n) (f : Rep α d)
    (g : Rep β e) (pts : Fin n → α) (pts' : Fin n → β) :
    0 ≤ frobInner (centerMatrix (gramMatrix f pts)) (centerMatrix (gramMatrix g pts')) := by exact aux_fgn2 _ _ _ _ (centerMatrix_gram_eq hn f pts) (centerMatrix_gram_eq hn g pts')

private lemma aux_div_nn (x y : ℝ) (h : 0 ≤ x) : 0 ≤ x / √y := by exact by positivity

private lemma aux_cka_nonneg {α β : Type*} {n d e : ℕ} (hn : 0 < n) (f : Rep α d)
    (g : Rep β e) (pts : Fin n → α) (pts' : Fin n → β) :
    0 ≤ cka (gramMatrix f pts) (gramMatrix g pts') := by exact aux_div_nn _ _ (frobInner_center_gram_nonneg hn f g pts pts')

private lemma aux_cka_le {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) : cka K L ≤ 1 := by simp only [_root_.le_of_abs_le, PlatonicRep.KernelIsometry.abs_cka_le_one]

/-- CKA of two Gram matrices lies in `[0, 1]`, also across modalities and feature dimensions. -/
theorem cka_gram_mem_unit_interval {α β : Type*} {n d e : ℕ} (hn : 0 < n) (f : Rep α d)
    (g : Rep β e) (pts : Fin n → α) (pts' : Fin n → β) :
    0 ≤ cka (gramMatrix f pts) (gramMatrix g pts') ∧
      cka (gramMatrix f pts) (gramMatrix g pts') ≤ 1 := by exact ⟨aux_cka_nonneg hn f g pts pts', aux_cka_le _ _⟩

private lemma aux_smul_row {n : ℕ} (c : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ∑ l, (c • K) i l = c * ∑ l, K i l := by exact aux_eq3 _ _ _ _ (Finset.mul_sum _ _ c) (smul_eq_mul c _) rfl

private lemma aux_smul_col {n : ℕ} (c : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ∑ k, (c • K) k j = c * ∑ k, K k j := by exact aux_eq3 _ _ _ _ (Finset.mul_sum _ _ c) (smul_eq_mul c _) rfl

private lemma aux_smul_total {n : ℕ} (c : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) : ∑ k, ∑ l, (c • K) k l = c * ∑ k, ∑ l, K k l := by simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma aux_smul_alg (c k r s t m q : ℝ) : c * k - c * r / m - c * s / m + c * t / q = c * (k - r / m - s / m + t / q) := by field_simp

private lemma aux_sma (c k r u t r1 u1 t1 m q x y : ℝ) (h : x = c * k - r1 / m - u1 / m + t1 / q)
    (h1 : r1 = c * r) (h2 : u1 = c * u) (h3 : t1 = c * t) (hy : y = k - r / m - u / m + t / q) : x = c * y := by
      subst h
      subst h1
      subst h2
      subst h3
      subst hy
      apply aux_smul_alg

private lemma aux_smul_ca {n : ℕ} (c : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    centerMatrix (c • K) i j = c * K i j - (∑ l, (c • K) i l) / n - (∑ k, (c • K) k j) / n + (∑ k, ∑ l, (c • K) k l) / (n : ℝ) ^ 2 := by exact aux_center_apply _ i j

private lemma aux_smul_ap0 {n : ℕ} (c : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    centerMatrix (c • K) i j = c * centerMatrix K i j := by exact aux_sma c _ _ _ _ _ _ _ _ _ _ _ (aux_smul_ca c K i j) (aux_smul_row c K i) (aux_smul_col c K j) (aux_smul_total c K) (aux_center_apply K i j)

private lemma aux_smul_apply {n : ℕ} (c : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    centerMatrix (c • K) i j = (c • centerMatrix K) i j := by exact aux_smul_ap0 c K i j

private lemma centerMatrix_smul {n : ℕ} (c : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    centerMatrix (c • K) = c • centerMatrix K := by exact mat_ext _ _ (aux_smul_apply c K)

private lemma frobInner_smul_left {n : ℕ} (c : ℝ) (K L : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (c • K) L = c * frobInner K L := by simp only [PlatonicRep.KernelIsometry.frobInner, Matrix.smul_apply, _root_.smul_eq_mul, Finset.mul_sum, _root_.mul_assoc]

private lemma aux_frob_smul_right {n : ℕ} (c : ℝ) (K L : Matrix (Fin n) (Fin n) ℝ) :
    frobInner K (c • L) = c * frobInner K L := by simp only [PlatonicRep.KernelIsometry.frobInner, Matrix.smul_apply, _root_.smul_eq_mul, Finset.mul_sum, _root_.mul_left_comm]

private lemma frobInner_smul_smul {n : ℕ} (c : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (c • K) (c • K) = c ^ 2 * frobInner K K := by simp only [frobInner_smul_left, aux_frob_smul_right, sq, mul_assoc]

private lemma aux_sq_eq (s F : ℝ) : s ^ 2 * F * F = (s * F) ^ 2 := by linarith

private lemma aux_sqrt (s F : ℝ) (hs : 0 < s) (hF : 0 < F) : √(s ^ 2 * F * F) = s * F := by
  rw [aux_sq_eq]
  rw [Real.sqrt_sq] <;> positivity

private lemma aux_div_eq (x y : ℝ) (h : y = x) (hx : 0 < x) : x / y = 1 := by
  subst h
  rw [div_self] <;> first | positivity | ring

private lemma ratio_eq_one (s F : ℝ) (hs : 0 < s) (hF : 0 < F) :
    s * F / √(s ^ 2 * F * F) = 1 := by exact aux_div_eq _ _ (aux_sqrt s F hs hF) (mul_pos hs hF)

private lemma aux_smul_dot {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) : (c • u) ⬝ᵥ (c • v) = c ^ 2 * (u ⬝ᵥ v) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring1

private lemma aux_gram_smul_apply {α : Type*} {n d : ℕ} (c : ℝ) (f : Rep α d) (pts : Fin n → α) (i j : Fin n) :
    gramMatrix (fun x => c • f x) pts i j = (c ^ 2 • gramMatrix f pts) i j := by exact aux_smul_dot c _ _

private lemma gramMatrix_smul {α : Type*} {n d : ℕ} (c : ℝ) (f : Rep α d) (pts : Fin n → α) :
    gramMatrix (fun x => c • f x) pts = c ^ 2 • gramMatrix f pts := by exact mat_ext _ _ (aux_gram_smul_apply c f pts)

private lemma aux_sim_rep {α : Type*} {d : ℕ} (f : Rep α d) (Q : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (c : ℝ) :
    (fun x => c • (Q *ᵥ f x) + b) = (fun x => Q *ᵥ (c • f x) + b) := by simp [mulVec_smul]

private lemma aux_cm_congr {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (h : A = B) : centerMatrix A = centerMatrix B := by
  ext i j
  simp [h]

private lemma aux_mat_trans {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℝ) (h : X = Y) (h' : Y = Z) : X = Z := by exact Eq.trans h h'

private lemma aux_cgs1 {α : Type*} {n d : ℕ} (c : ℝ) (f : Rep α d) (pts : Fin n → α) :
    centerMatrix (gramMatrix (fun x => c • f x) pts) = centerMatrix (c ^ 2 • gramMatrix f pts) := by exact aux_cm_congr _ _ (gramMatrix_smul c f pts)

private lemma aux_center_gram_smul {α : Type*} {n d : ℕ} (c : ℝ) (f : Rep α d) (pts : Fin n → α) :
    centerMatrix (gramMatrix (fun x => c • f x) pts) = c ^ 2 • centerMatrix (gramMatrix f pts) := by exact aux_mat_trans _ _ _ (aux_cgs1 c f pts) (centerMatrix_smul _ _)

private lemma aux_sc1 {α : Type*} {n d : ℕ} (f : Rep α d)
    (pts : Fin n → α) (Q : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (c : ℝ) :
    centerMatrix (gramMatrix (fun x => c • (Q *ᵥ f x) + b) pts) =
      centerMatrix (gramMatrix (fun x => Q *ᵥ (c • f x) + b) pts) := by simp [aux_sim_rep]

private lemma aux_sc2 {α : Type*} {n d : ℕ} (hn : 0 < n) (f : Rep α d)
    (pts : Fin n → α) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (b : Fin d → ℝ) (c : ℝ) :
    centerMatrix (gramMatrix (fun x => Q *ᵥ (c • f x) + b) pts) = centerMatrix (gramMatrix (fun x => c • f x) pts) := by exact centerMatrix_gram_rigid_invariant hn _ pts Q hQ b

private lemma aux_sc3 {α : Type*} {n d : ℕ} (f : Rep α d) (M : Matrix (Fin n) (Fin n) ℝ)
    (pts : Fin n → α) (Q : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (c : ℝ)
    (h : centerMatrix (gramMatrix (fun x => Q *ᵥ (c • f x) + b) pts) = M) :
    centerMatrix (gramMatrix (fun x => c • (Q *ᵥ f x) + b) pts) = M := by
      subst h
      simp [aux_sim_rep]

private lemma aux_sim_center {α : Type*} {n d : ℕ} (hn : 0 < n) (f : Rep α d)
    (pts : Fin n → α) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (b : Fin d → ℝ) (c : ℝ) :
    centerMatrix (gramMatrix (fun x => c • (Q *ᵥ f x) + b) pts) = centerMatrix (gramMatrix (fun x => c • f x) pts) := by exact aux_sc3 f _ pts Q b c (aux_sc2 hn f pts Q hQ b c)

private lemma centerMatrix_gram_similarity {α : Type*} {n d : ℕ} (hn : 0 < n) (f : Rep α d)
    (pts : Fin n → α) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (b : Fin d → ℝ) (c : ℝ) :
    centerMatrix (gramMatrix (fun x => c • (Q *ᵥ f x) + b) pts) =
      c ^ 2 • centerMatrix (gramMatrix f pts) := by exact aux_mat_trans _ _ _ (aux_sim_center hn f pts Q hQ b c) (aux_center_gram_smul c f pts)

private lemma aux_ck (p q r p1 q1 : ℝ) (h1 : p = p1) (h2 : q = q1) : p / √(q * r) = p1 / √(q1 * r) := by exact Eq.trans (congrArg (fun x => p / x) (congrArg (fun x => √x) (congrArg (fun x => x * r) h2))) (congrArg (fun x => x / √(q1 * r)) h1)

private lemma aux_fc1 {n : ℕ} (A A' B : Matrix (Fin n) (Fin n) ℝ) (h : A = A') : frobInner A B = frobInner A' B := by
  subst h
  exact Eq.refl (frobInner A B)

private lemma aux_fc2 {n : ℕ} (A A' : Matrix (Fin n) (Fin n) ℝ) (h : A = A') : frobInner A A = frobInner A' A' := by
  subst h
  exact Eq.refl (frobInner A A)

private lemma aux_fk1 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (h : A = s • B) :
    frobInner A B = s * frobInner B B := by
      subst h
      apply frobInner_smul_left

private lemma aux_fk2a {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (h : A = s • B) :
    frobInner A A = frobInner (s • B) (s • B) := by apply aux_fc2 <;> assumption

private lemma aux_fk2b {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (h : A = C) (e : frobInner C C = r) :
    frobInner A A = r := by
      subst h
      subst e
      exact Eq.refl (frobInner A A)

private lemma aux_fk2c {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    frobInner (s • B) (s • B) = s ^ 2 * frobInner B B := by exact frobInner_smul_smul s B

private lemma aux_fk2f {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (h : A = s • B)
    (e : frobInner (s • B) (s • B) = s ^ 2 * frobInner B B) : frobInner A A = s ^ 2 * frobInner B B := by exact Eq.trans (congr (congrArg frobInner h) h) e

private lemma aux_fk2 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (h : A = s • B) :
    frobInner A A = s ^ 2 * frobInner B B := by exact aux_fk2f A B s h (aux_fk2c B s)

private lemma aux_cka_smul_eq {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (h : centerMatrix K = s • centerMatrix L) :
    cka K L = s * frobInner (centerMatrix L) (centerMatrix L) / √(s ^ 2 * frobInner (centerMatrix L) (centerMatrix L) * frobInner (centerMatrix L) (centerMatrix L)) := by exact aux_ck _ _ _ _ _ (aux_fk1 _ _ s h) (aux_fk2 _ _ s h)

private lemma aux_cka_smul {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (hs : 0 < s)
    (h : centerMatrix K = s • centerMatrix L)
    (hpos : 0 < frobInner (centerMatrix L) (centerMatrix L)) : cka K L = 1 := by exact aux_trans4 _ _ _ (aux_cka_smul_eq K L s h) (ratio_eq_one s _ hs hpos)

private lemma aux_c_sq (c : ℝ) (hc : c ≠ 0) : 0 < c ^ 2 := by exact sq_pos_of_ne_zero hc

/-- CKA is exactly `1` between `f` and any similarity transform of `f`. -/
theorem cka_similarity_eq_one {α : Type*} {n d : ℕ} (hn : 0 < n) (f : Rep α d)
    (pts : Fin n → α) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (b : Fin d → ℝ) (c : ℝ)
    (hc : c ≠ 0)
    (hpos : 0 < frobInner (centerMatrix (gramMatrix f pts)) (centerMatrix (gramMatrix f pts))) :
    cka (gramMatrix (fun x => c • (Q *ᵥ f x) + b) pts) (gramMatrix f pts) = 1 := by exact aux_cka_smul _ _ _ (aux_c_sq c hc) (centerMatrix_gram_similarity hn f pts Q hQ b c) hpos

/-! ### No-Go: CKA is not invariant under `GL_2` -/

/-- The four points `±e₁, ±e₂` in the plane. -/
def crossRep : Rep (Fin 4) 2 := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

/-- The anisotropic stretch `diag(1, 2)`. -/
def stretch : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

private lemma cf_zero {d : ℕ} (f : Rep (Fin 4) d) (a : Fin d) (h : ∑ l, f l a = 0) (i : Fin 4) :
    centeredFeatures f id i a = f i a := by simp [centeredFeatures, h]

private lemma stretch_zero (v : Fin 2 → ℝ) : (stretch *ᵥ v) 0 = v 0 := by
  rw [PlatonicRep.KernelIsometry.stretch]
  simp [_root_.dotProduct]

private lemma stretch_one0 (v : Fin 2 → ℝ) : (stretch *ᵥ v) 1 = stretch 1 0 * v 0 + stretch 1 1 * v 1 := by simp only [mulVec, dotProduct, Fin.sum_univ_two]

private lemma aux_two (a b x y : ℝ) (ha : a = 0) (hb : b = 2) : a * x + b * y = 2 * y := by exact Eq.trans (Eq.trans (congrArg (fun x => x + b * y) (congrArg (fun x_1 => x_1 * x) ha)) (show 0 * x + b * y = b * y from by ring)) (congrArg (fun x => x * y) hb)

private lemma st10 : stretch 1 0 = 0 := by simp [PlatonicRep.KernelIsometry.stretch]

private lemma st11 : stretch 1 1 = 2 := by simp [stretch]

private lemma stretch_one1 (v : Fin 2 → ℝ) : stretch 1 0 * v 0 + stretch 1 1 * v 1 = 2 * v 1 := by exact aux_two _ _ _ _ st10 st11

private lemma stretch_one (v : Fin 2 → ℝ) : (stretch *ᵥ v) 1 = 2 * v 1 := by simp only [stretch_one0, stretch_one1]

private lemma col_c0 : ∑ l, crossRep l 0 = 0 := by
  rw [Fin.sum_univ_four]
  simp [PlatonicRep.KernelIsometry.crossRep]

private lemma col_c1 : ∑ l, crossRep l 1 = 0 := by
  rw [Fin.sum_univ_four]
  simp [PlatonicRep.KernelIsometry.crossRep]

private lemma col_s0 : ∑ l, (stretch *ᵥ crossRep l) 0 = 0 := by simp only [stretch_zero, col_c0]

private lemma cr1 : crossRep 0 1 = 0 ∧ crossRep 1 1 = 0 ∧ crossRep 2 1 = 1 ∧ crossRep 3 1 = -1 := by simp [PlatonicRep.KernelIsometry.crossRep]

private lemma col_c1two : ∑ l, 2 * crossRep l 1 = 0 := by
  rw [Fin.sum_univ_four]
  simp [cr1]

private lemma col_s1 : ∑ l, (stretch *ᵥ crossRep l) 1 = 0 := by simp only [stretch_one, col_c1two]

private lemma cf_c0 (i : Fin 4) : centeredFeatures crossRep id i 0 = crossRep i 0 := by exact cf_zero _ _ col_c0 i

private lemma cf_c1 (i : Fin 4) : centeredFeatures crossRep id i 1 = crossRep i 1 := by exact cf_zero _ _ col_c1 i

private lemma cf_s0' (i : Fin 4) :
    centeredFeatures (fun x => stretch *ᵥ crossRep x) id i 0 = (stretch *ᵥ crossRep i) 0 := by exact cf_zero _ _ col_s0 i

private lemma cf_s1' (i : Fin 4) :
    centeredFeatures (fun x => stretch *ᵥ crossRep x) id i 1 = (stretch *ᵥ crossRep i) 1 := by exact cf_zero _ _ col_s1 i

private lemma cf_s0 (i : Fin 4) :
    centeredFeatures (fun x => stretch *ᵥ crossRep x) id i 0 = crossRep i 0 := by exact aux_trans4 _ _ _ (cf_s0' i) (stretch_zero _)

private lemma cf_s1 (i : Fin 4) :
    centeredFeatures (fun x => stretch *ᵥ crossRep x) id i 1 = 2 * crossRep i 1 := by exact aux_trans4 _ _ _ (cf_s1' i) (stretch_one _)

private lemma two_sum (F : Fin 2 → Fin 2 → ℝ) : ∑ a, ∑ b, F a b = F 0 0 + F 0 1 + (F 1 0 + F 1 1) := by simpa using Fin.sum_univ_two

private lemma frob_sq2 (X Y : Matrix (Fin 4) (Fin 2) ℝ) :
    ∑ a, ∑ b, (∑ i, X i a * Y i b) ^ 2 = (∑ i, X i 0 * Y i 0) ^ 2 + (∑ i, X i 0 * Y i 1) ^ 2
      + ((∑ i, X i 1 * Y i 0) ^ 2 + (∑ i, X i 1 * Y i 1) ^ 2) := by exact two_sum _

private lemma frob_two (X Y : Matrix (Fin 4) (Fin 2) ℝ) :
    frobInner (X * Xᵀ) (Y * Yᵀ) = (∑ i, X i 0 * Y i 0) ^ 2 + (∑ i, X i 0 * Y i 1) ^ 2
      + ((∑ i, X i 1 * Y i 0) ^ 2 + (∑ i, X i 1 * Y i 1) ^ 2) := by exact aux_trans4 _ _ _ (frobInner_gram_eq_sum_sq X Y) (frob_sq2 X Y)

private lemma four_pos : 0 < 4 := by omega

private lemma cg4 (f : Rep (Fin 4) 2) :
    centerMatrix (gramMatrix f id) = centeredFeatures f id * (centeredFeatures f id)ᵀ := by exact centerMatrix_gram_eq (by omega) f _

private lemma frob_cf0 (f g : Rep (Fin 4) 2) :
    frobInner (centerMatrix (gramMatrix f id)) (centerMatrix (gramMatrix g id)) =
      frobInner (centeredFeatures f id * (centeredFeatures f id)ᵀ) (centeredFeatures g id * (centeredFeatures g id)ᵀ) := by simp [cg4]

private lemma frob_cf (f g : Rep (Fin 4) 2) :
    frobInner (centerMatrix (gramMatrix f id)) (centerMatrix (gramMatrix g id)) =
      (∑ i, centeredFeatures f id i 0 * centeredFeatures g id i 0) ^ 2
      + (∑ i, centeredFeatures f id i 0 * centeredFeatures g id i 1) ^ 2
      + ((∑ i, centeredFeatures f id i 1 * centeredFeatures g id i 0) ^ 2
      + (∑ i, centeredFeatures f id i 1 * centeredFeatures g id i 1) ^ 2) := by simp only [cg4, frob_two]

private lemma raw_cc : frobInner (centerMatrix (gramMatrix crossRep id)) (centerMatrix (gramMatrix crossRep id)) =
      (∑ i, crossRep i 0 * crossRep i 0) ^ 2 + (∑ i, crossRep i 0 * crossRep i 1) ^ 2
      + ((∑ i, crossRep i 1 * crossRep i 0) ^ 2 + (∑ i, crossRep i 1 * crossRep i 1) ^ 2) := by simp only [frob_cf, cf_c0, cf_c1]

private lemma raw_sc : frobInner (centerMatrix (gramMatrix (fun x => stretch *ᵥ crossRep x) id))
      (centerMatrix (gramMatrix crossRep id)) =
      (∑ i, crossRep i 0 * crossRep i 0) ^ 2 + (∑ i, crossRep i 0 * crossRep i 1) ^ 2
      + ((∑ i, 2 * crossRep i 1 * crossRep i 0) ^ 2 + (∑ i, 2 * crossRep i 1 * crossRep i 1) ^ 2) := by simp only [frob_cf, cf_c0, cf_c1, cf_s0, cf_s1]

private lemma raw_ss : frobInner (centerMatrix (gramMatrix (fun x => stretch *ᵥ crossRep x) id))
      (centerMatrix (gramMatrix (fun x => stretch *ᵥ crossRep x) id)) =
      (∑ i, crossRep i 0 * crossRep i 0) ^ 2 + (∑ i, crossRep i 0 * (2 * crossRep i 1)) ^ 2
      + ((∑ i, 2 * crossRep i 1 * crossRep i 0) ^ 2 + (∑ i, 2 * crossRep i 1 * (2 * crossRep i 1)) ^ 2) := by simp only [frob_cf, cf_s0, cf_s1]

private lemma m00 : ∑ i, crossRep i 0 * crossRep i 0 = 1 + 1 := by
  rw [Fin.sum_univ_four]
  simp [crossRep]

private lemma m01 : ∑ i, crossRep i 0 * crossRep i 1 = 0 := by
  rw [Fin.sum_univ_four]
  simp [PlatonicRep.KernelIsometry.crossRep]

private lemma m10 : ∑ i, crossRep i 1 * crossRep i 0 = 0 := by
  rw [Fin.sum_univ_four]
  simp [crossRep]

private lemma m11 : ∑ i, crossRep i 1 * crossRep i 1 = 1 + 1 := by
  rw [Fin.sum_univ_four]
  simp [crossRep]

private lemma s01 : ∑ i, crossRep i 0 * (2 * crossRep i 1) = 0 := by
  rw [Fin.sum_univ_four]
  simp [PlatonicRep.KernelIsometry.crossRep]

private lemma s10 : ∑ i, 2 * crossRep i 1 * crossRep i 0 = 0 := by
  rw [Fin.sum_univ_four]
  simp [PlatonicRep.KernelIsometry.crossRep]

private lemma s11 : ∑ i, 2 * crossRep i 1 * crossRep i 1 = 2 + 2 := by
  rw [Fin.sum_univ_four]
  simp [PlatonicRep.KernelIsometry.crossRep]

private lemma t11 : ∑ i, 2 * crossRep i 1 * (2 * crossRep i 1) = 2 * 2 + 2 * 2 := by
  rw [Fin.sum_univ_four]
  simp [cr1]

private lemma n_cc : ((1 : ℝ) + 1) ^ 2 + 0 ^ 2 + (0 ^ 2 + (1 + 1) ^ 2) = 8 := by norm_num

private lemma n_sc : ((1 : ℝ) + 1) ^ 2 + 0 ^ 2 + (0 ^ 2 + (2 + 2) ^ 2) = 20 := by norm_num

private lemma n_ss : ((1 : ℝ) + 1) ^ 2 + 0 ^ 2 + (0 ^ 2 + (2 * 2 + 2 * 2) ^ 2) = 68 := by norm_num

private lemma val_sc (F : ℝ) (h : F = (∑ i, crossRep i 0 * crossRep i 0) ^ 2 + (∑ i, crossRep i 0 * crossRep i 1) ^ 2
      + ((∑ i, 2 * crossRep i 1 * crossRep i 0) ^ 2 + (∑ i, 2 * crossRep i 1 * crossRep i 1) ^ 2)) : F = 20 := by
        subst h
        simp only [m00, m01, s10, s11, n_sc]

private lemma val_ss (F : ℝ) (h : F = (∑ i, crossRep i 0 * crossRep i 0) ^ 2 + (∑ i, crossRep i 0 * (2 * crossRep i 1)) ^ 2
      + ((∑ i, 2 * crossRep i 1 * crossRep i 0) ^ 2 + (∑ i, 2 * crossRep i 1 * (2 * crossRep i 1)) ^ 2)) : F = 68 := by
        subst h
        simp only [m00, s01, s10, t11, n_ss]

private lemma val_cc (F : ℝ) (h : F = (∑ i, crossRep i 0 * crossRep i 0) ^ 2 + (∑ i, crossRep i 0 * crossRep i 1) ^ 2
      + ((∑ i, crossRep i 1 * crossRep i 0) ^ 2 + (∑ i, crossRep i 1 * crossRep i 1) ^ 2)) : F = 8 := by
        subst h
        simp only [m00, m01, m10, m11, n_cc]

private lemma aux_fsc : frobInner (centerMatrix (gramMatrix (fun x => stretch *ᵥ crossRep x) id))
      (centerMatrix (gramMatrix crossRep id)) = 20 := by exact val_sc (frobInner (centerMatrix (gramMatrix (fun x => stretch *ᵥ crossRep x) id)) (centerMatrix (gramMatrix crossRep id))) raw_sc

private lemma aux_fss : frobInner (centerMatrix (gramMatrix (fun x => stretch *ᵥ crossRep x) id))
      (centerMatrix (gramMatrix (fun x => stretch *ᵥ crossRep x) id)) = 68 := by simp only [PlatonicRep.KernelIsometry.val_ss, PlatonicRep.KernelIsometry.raw_ss]

private lemma aux_fcc : frobInner (centerMatrix (gramMatrix crossRep id)) (centerMatrix (gramMatrix crossRep id)) = 8 := by simp only [PlatonicRep.KernelIsometry.val_cc, PlatonicRep.KernelIsometry.raw_cc]

private lemma cka_of_vals {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) (h1 : frobInner (centerMatrix K) (centerMatrix L) = 20)
    (h2 : frobInner (centerMatrix K) (centerMatrix K) = 68) (h3 : frobInner (centerMatrix L) (centerMatrix L) = 8) :
    cka K L = 20 / √(68 * 8) := by simp [cka, h1, h2, h3]

private lemma cka_stretch_value :
    cka (gramMatrix (fun x => stretch *ᵥ crossRep x) id) (gramMatrix crossRep id)
      = 20 / √(68 * 8) := by simp only [cka_of_vals, aux_fsc, aux_fss, aux_fcc]

private lemma aux_num1 : (20 : ℝ) < √(68 * 8) := by exact Real.lt_sqrt_of_sq_lt (by nlinarith [])

private lemma aux_num2 (x : ℝ) (h : 20 < x) : 20 / x < 1 := by exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)])

private lemma aux_num : (20 : ℝ) / √(68 * 8) < 1 := by exact aux_num2 _ aux_num1

private lemma aux_det_stretch : stretch.det = 2 := by simp only [stretch, det_fin_two_of, mul_zero, sub_zero, one_mul]

private lemma aux_u2 (x : ℝ) (h : x = 2) : IsUnit x := by
  subst h
  simpa using isUnit_iff_ne_zero

private lemma aux_unit_stretch : IsUnit stretch.det := by exact aux_u2 _ aux_det_stretch

private lemma aux_pos0 (x : ℝ) (h : x = 8) : 0 < x := by exact by linarith

private lemma aux_pos_cross : 0 < frobInner (centerMatrix (gramMatrix crossRep id)) (centerMatrix (gramMatrix crossRep id)) := by exact aux_pos0 _ aux_fcc

private lemma aux_lt0 (x y : ℝ) (h : x = y) (h1 : y < 1) : x < 1 := by exact lt_of_eq_of_lt ‹_› ‹_›

private lemma aux_lt : cka (gramMatrix (fun x => stretch *ᵥ crossRep x) id) (gramMatrix crossRep id) < 1 := by exact aux_lt0 _ _ cka_stretch_value aux_num

/-- The explicit witness: `diag(1, 2)` is invertible and pushes CKA strictly below `1`. -/
theorem cka_stretch_lt_one :
    IsUnit stretch.det ∧
      0 < frobInner (centerMatrix (gramMatrix crossRep id))
        (centerMatrix (gramMatrix crossRep id)) ∧
      cka (gramMatrix (fun x => stretch *ᵥ crossRep x) id) (gramMatrix crossRep id) < 1 := by
  exact ⟨aux_unit_stretch, aux_pos_cross, aux_lt⟩

private lemma aux_nogo (h1 : IsUnit stretch.det) (h2 : 0 < frobInner (centerMatrix (gramMatrix crossRep id)) (centerMatrix (gramMatrix crossRep id)))
    (h3 : cka (gramMatrix (fun x => stretch *ᵥ crossRep x) id) (gramMatrix crossRep id) ≠ 1) :
    ¬ ∀ (f : Rep (Fin 4) 2) (A : Matrix (Fin 2) (Fin 2) ℝ), IsUnit A.det →
      0 < frobInner (centerMatrix (gramMatrix f id)) (centerMatrix (gramMatrix f id)) →
      cka (gramMatrix (fun x => A *ᵥ f x) id) (gramMatrix f id) = 1 := by exact fun h => h3 (h _ _ h1 h2)

private lemma aux_ne : cka (gramMatrix (fun x => stretch *ᵥ crossRep x) id) (gramMatrix crossRep id) ≠ 1 := by linarith [aux_lt]

/-- **No-Go.** Linear CKA is not invariant under general invertible linear maps. -/
theorem cka_not_gl_invariant :
    ¬ ∀ (f : Rep (Fin 4) 2) (A : Matrix (Fin 2) (Fin 2) ℝ), IsUnit A.det →
      0 < frobInner (centerMatrix (gramMatrix f id)) (centerMatrix (gramMatrix f id)) →
      cka (gramMatrix (fun x => A *ᵥ f x) id) (gramMatrix f id) = 1 := by exact aux_nogo aux_unit_stretch aux_pos_cross aux_ne

end PlatonicRep.KernelIsometry
