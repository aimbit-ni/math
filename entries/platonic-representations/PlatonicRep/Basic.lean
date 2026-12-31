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
# Shared definitions: representations, kernels, Gram matrices and linear CKA

Every other module of the library imports this file, so a theorem of one module applies to the
objects of another one without unfolding. The file also proves the boundary cases of the
definitions `centerMatrix` and `cka`, and the norm inequalities for `l2norm`.
-/

open Matrix

namespace PlatonicRep

/-- A representation of the inputs `α` by `d` real features. -/
abbrev Rep (α : Type*) (d : ℕ) := α → (Fin d → ℝ)

/-- Euclidean norm of a coordinate vector. -/
noncomputable def l2norm {d : ℕ} (v : Fin d → ℝ) : ℝ := √(v ⬝ᵥ v)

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

/-- Empirical Gram matrix of `n` sample points. -/
def gramMatrix {α : Type*} {n d : ℕ} (f : Rep α d) (pts : Fin n → α) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => repKernel f (pts i) (pts j)

/-- Gram matrix of a representation whose inputs are the `n` sample points themselves. -/
abbrev gramMatrixFin {n d : ℕ} (f : Rep (Fin n) d) : Matrix (Fin n) (Fin n) ℝ := gramMatrix f id

/-- Double centering `K ↦ H K H` with `H = 1 - (1/n) 11ᵀ`, written entrywise.

Boundary case `n = 0`: the matrix over `Fin 0` has no entries, and `(∑ l, K i l) / n = 0` by
Mathlib's convention for division by zero, so the definition is vacuous there. The CKA theorems
that need a nondegenerate sample assume `0 < n` or a positive Frobenius norm. -/
noncomputable def centerMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    K i j - (∑ l, K i l) / n - (∑ k, K k j) / n + (∑ k, ∑ l, K k l) / (n : ℝ) ^ 2

/-- Frobenius inner product. -/
def frobInner {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, K i j * L i j

/-- Linear centered kernel alignment.

If one of the two centered matrices vanishes, numerator and denominator are both zero, and
Mathlib's total division of real numbers gives `0 / 0 = 0` (`cka_eq_zero_of_center_left`,
`cka_eq_zero_of_center_right`). For Gram matrices this happens at `n ≤ 1` (`centerMatrix_eq_zero_of_le_one`), at `d = 0`, and for a
constant feature map `f x = c` (`centerMatrix_gram_const`, which covers `d = 0` too). In these
cases the CKA of a representation with itself is `0` and not `1`. The theorem
`KernelIsometry.cka_similarity_eq_one` therefore assumes that the centered Gram matrix has a
positive Frobenius norm. -/
noncomputable def cka {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobInner (centerMatrix K) (centerMatrix L) /
    √(frobInner (centerMatrix K) (centerMatrix K) * frobInner (centerMatrix L) (centerMatrix L))

/-! ### Degenerate cases of centering and CKA -/

private lemma matrix_eq_zero_of_entries {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, M i j = 0) : M = 0 := by
      ext i j
      simp [h]

private lemma centerMatrix_fin_one_entry (K : Matrix (Fin 1) (Fin 1) ℝ) :
    centerMatrix K 0 0 = 0 := by simp [centerMatrix]

private lemma fin_one_eq (i : Fin 1) : i = 0 := by grind (splits := 4) (ematch := 3)

private lemma centerMatrix_fin_one_entries (K : Matrix (Fin 1) (Fin 1) ℝ) (i j : Fin 1) :
    centerMatrix K i j = 0 := by simp only [fin_one_eq, centerMatrix_fin_one_entry]

private lemma centerMatrix_fin_one (K : Matrix (Fin 1) (Fin 1) ℝ) : centerMatrix K = 0 := by exact matrix_eq_zero_of_entries _ (centerMatrix_fin_one_entries K)

private lemma centerMatrix_case_one {n : ℕ} (hn : n = 1) (K : Matrix (Fin n) (Fin n) ℝ) :
    centerMatrix K = 0 := by
      subst hn
      apply centerMatrix_fin_one

private lemma eq_one_of_index {n : ℕ} (hn : n ≤ 1) (i : Fin n) : n = 1 := by linarith [Fin.pos i]

private lemma entry_of_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : M = 0) (i j : Fin n) :
    M i j = 0 := by
      subst h
      rfl

private lemma centerMatrix_entry_of_le_one {n : ℕ} (hn : n ≤ 1) (K : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : centerMatrix K i j = 0 := by
      apply entry_of_eq_zero
      apply centerMatrix_case_one
      exact eq_one_of_index ‹_› ‹_›

/-- With at most one sample point every centered matrix vanishes. -/
theorem centerMatrix_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (K : Matrix (Fin n) (Fin n) ℝ) :
    centerMatrix K = 0 := by exact matrix_eq_zero_of_entries _ (centerMatrix_entry_of_le_one hn K)

private lemma const_center_value {n : ℕ} (hn : (n : ℝ) ≠ 0) (s : ℝ) :
    s - (n * s) / n - (n * s) / n + (n * (n * s)) / (n : ℝ) ^ 2 = 0 := by field_simp; ring

private lemma nat_ne_zero_of_index {n : ℕ} (i : Fin n) : n ≠ 0 := by
  intro h
  subst h
  cases i
  contradiction

private lemma cast_ne_zero_of_index {n : ℕ} (i : Fin n) : (n : ℝ) ≠ 0 := by
  intro h
  have := @nat_ne_zero_of_index
  aesop (add safe nat_ne_zero_of_index)

private lemma centerMatrix_const_value {n : ℕ} (s : ℝ) (i j : Fin n) :
    centerMatrix (Matrix.of fun _ _ : Fin n => s) i j =
      s - (n * s) / n - (n * s) / n + (n * (n * s)) / (n : ℝ) ^ 2 := by simp [centerMatrix]

private lemma centerMatrix_const_entry {n : ℕ} (s : ℝ) (i j : Fin n) :
    centerMatrix (Matrix.of fun _ _ : Fin n => s) i j = 0 := by
      rw [centerMatrix_const_value]
      apply const_center_value
      intro h
      exact cast_ne_zero_of_index ‹_› ‹_›

private lemma centerMatrix_const {n : ℕ} (s : ℝ) :
    centerMatrix (Matrix.of fun _ _ : Fin n => s) = 0 := by exact matrix_eq_zero_of_entries _ (centerMatrix_const_entry s)

/-- The centered Gram matrix of a constant feature map vanishes. -/
theorem centerMatrix_gram_const {α : Type*} {n d : ℕ} (c : Fin d → ℝ) (pts : Fin n → α) :
    centerMatrix (gramMatrix (fun _ => c) pts) = 0 := by exact centerMatrix_const _

private lemma cka_eq_zero_of_frobInner {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ)
    (h : frobInner (centerMatrix K) (centerMatrix L) = 0) : cka K L = 0 := by simp [cka, h]

private lemma frobInner_of_left_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (h : A = 0) :
    frobInner A B = 0 := by simp [frobInner, h]

private lemma frobInner_of_right_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (h : B = 0) :
    frobInner A B = 0 := by simp [frobInner, h]

/-- CKA is `0` if the first centered matrix vanishes. -/
theorem cka_eq_zero_of_center_left {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ)
    (h : centerMatrix K = 0) : cka K L = 0 := by exact cka_eq_zero_of_frobInner K L (frobInner_of_left_zero _ _ h)

/-- CKA is `0` if the second centered matrix vanishes. -/
theorem cka_eq_zero_of_center_right {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ)
    (h : centerMatrix L = 0) : cka K L = 0 := by exact cka_eq_zero_of_frobInner K L (frobInner_of_right_zero _ _ h)

/-! ### The Euclidean norm of coordinate vectors -/

/-- `l2norm` is the norm of `EuclideanSpace`. -/
theorem l2norm_eq_norm {d : ℕ} (v : Fin d → ℝ) :
    l2norm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by rw [norm_eq_sqrt_real_inner]; solve_by_elim

/-- Triangle inequality. -/
theorem l2norm_add_le {d : ℕ} (u v : Fin d → ℝ) : l2norm (u + v) ≤ l2norm u + l2norm v := by simp only [l2norm_eq_norm, WithLp.toLp_add, norm_add_le]

/-- Absolute homogeneity. -/
theorem l2norm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) : l2norm (c • v) = |c| * l2norm v := by simp only [l2norm_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- A vector and its negative have the same norm. -/
theorem l2norm_neg {d : ℕ} (v : Fin d → ℝ) : l2norm (-v) = l2norm v := by simp only [l2norm_eq_norm, WithLp.toLp_neg, _root_.norm_neg]

private lemma toLp_sum_fin {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    (WithLp.toLp 2 (∑ i, v i) : EuclideanSpace ℝ (Fin d)) = ∑ i, WithLp.toLp 2 (v i) := by exact WithLp.toLp_sum _ _ _ v

/-- Triangle inequality for finite sums. -/
theorem l2norm_sum_le {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    l2norm (∑ i, v i) ≤ ∑ i, l2norm (v i) := by simp only [l2norm_eq_norm, toLp_sum_fin, norm_sum_le]

end PlatonicRep
