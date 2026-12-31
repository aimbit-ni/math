-- SPDX-License-Identifier: MIT
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Weight-space gauge quotients (`theta`) and canonical expert merging (`hive`)

Permutations of hidden neurons and orthogonal changes of the hidden frame leave function and kernel
unchanged, but averaging raw weights across such copies can give the zero function. Transport into
a common frame makes heads comparable and lets two experts share one backbone.
-/

open Matrix

namespace PlatonicRep.ThetaWeightSpace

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

/-- Hidden layer of a two-layer network. -/
def mlpHidden {d m : ℕ} (Win : Matrix (Fin d) (Fin m) ℝ) (φ : ℝ → ℝ) : Rep (Fin m → ℝ) d :=
  fun x i => φ ((Win *ᵥ x) i)

/-- Output of a two-layer network. -/
def mlpEval {k d m : ℕ} (Wout : Matrix (Fin k) (Fin d) ℝ) (Win : Matrix (Fin d) (Fin m) ℝ)
    (φ : ℝ → ℝ) (x : Fin m → ℝ) : Fin k → ℝ :=
  Wout *ᵥ mlpHidden Win φ x

/-- A linear head on a representation. -/
def netEval {α : Type*} {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (h : Rep α d) (x : α) :
    Fin k → ℝ := W *ᵥ h x

/-- The ReLU activation. -/
noncomputable def relu (t : ℝ) : ℝ := max t 0

/-! ### Gauge invariance of function and kernel -/

private lemma mlpHidden_perm {d m : ℕ} (Win : Matrix (Fin d) (Fin m) ℝ) (φ : ℝ → ℝ)
    (π : Equiv.Perm (Fin d)) (x : Fin m → ℝ) :
    mlpHidden (Win.submatrix π id) φ x = fun i => mlpHidden Win φ x (π i) := by
      funext x1
      rfl

private lemma dotProduct_comp_perm {d : ℕ} (π : Equiv.Perm (Fin d)) (u v : Fin d → ℝ) :
    (u ∘ π) ⬝ᵥ (v ∘ π) = u ⬝ᵥ v := by exact comp_equiv_dotProduct_comp_equiv u v π

private lemma dotProduct_perm {d : ℕ} (π : Equiv.Perm (Fin d)) (u v : Fin d → ℝ) :
    (fun i => u (π i)) ⬝ᵥ (fun i => v (π i)) = u ⬝ᵥ v := by exact dotProduct_comp_perm π u v

private lemma mulVec_perm_apply {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (π : Equiv.Perm (Fin d))
    (v : Fin d → ℝ) (i : Fin k) :
    (W.submatrix id π *ᵥ (fun i => v (π i))) i = (W *ᵥ v) i := by apply dotProduct_perm

private lemma mulVec_perm {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (π : Equiv.Perm (Fin d))
    (v : Fin d → ℝ) : W.submatrix id π *ᵥ (fun i => v (π i)) = W *ᵥ v := by aesop (add safe mulVec_perm_apply)

/-- Permuting hidden neurons leaves the output unchanged, for every activation. -/
theorem mlpEval_perm_invariant {k d m : ℕ} (Wout : Matrix (Fin k) (Fin d) ℝ)
    (Win : Matrix (Fin d) (Fin m) ℝ) (φ : ℝ → ℝ) (π : Equiv.Perm (Fin d)) (x : Fin m → ℝ) :
    mlpEval (Wout.submatrix id π) (Win.submatrix π id) φ x = mlpEval Wout Win φ x := by simp only [mlpEval, mlpHidden_perm, mulVec_perm]

/-- Permuting hidden neurons leaves the hidden kernel unchanged, for every activation. -/
theorem mlpHidden_kernel_perm_invariant {d m : ℕ} (Win : Matrix (Fin d) (Fin m) ℝ) (φ : ℝ → ℝ)
    (π : Equiv.Perm (Fin d)) (x y : Fin m → ℝ) :
    repKernel (mlpHidden (Win.submatrix π id) φ) x y = repKernel (mlpHidden Win φ) x y := by simp only [repKernel, mlpHidden_perm, dotProduct_perm]

private lemma head_assoc {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : (W * Qᵀ) *ᵥ (Q *ᵥ v) = (W * (Qᵀ * Q)) *ᵥ v := by simp only [mulVec_mulVec, Matrix.mul_assoc]

private lemma mul_eq_self_of_eq_one {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M = 1) : W * M = W := by
      ext i j
      simp [hM]

private lemma head_trans {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) (x : Fin k → ℝ) (e : x = (W * M) *ᵥ v) (hM : M = 1) : x = W *ᵥ v := by
      funext x1
      simp [e, hM]

private lemma head_cancel {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Qᵀ * Q = 1) (v : Fin d → ℝ) : (W * Qᵀ) *ᵥ (Q *ᵥ v) = W *ᵥ v := by exact head_trans W _ v _ (head_assoc W Q v) hQ

private lemma mulVec_dotProduct_mulVec {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1)
    (u v : Fin d → ℝ) : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by simp_all [dotProduct_mulVec, vecMul_mulVec]

/-- An orthogonal change of the hidden frame leaves the output unchanged. -/
theorem netEval_gauge_invariant {α : Type*} {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (h : Rep α d)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : IsOrthogonal Q) (x : α) :
    netEval (W * Qᵀ) (fun x => Q *ᵥ h x) x = netEval W h x := by exact head_cancel W Q hQ.1 _

/-- An orthogonal change of the hidden frame leaves the kernel unchanged. -/
theorem repKernel_gauge_invariant {α : Type*} {d : ℕ} (h : Rep α d)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : IsOrthogonal Q) (x y : α) :
    repKernel (fun x => Q *ᵥ h x) x y = repKernel h x y := by exact mulVec_dotProduct_mulVec Q hQ.1 _ _

/-! ### No-Go: naive averaging of raw weights -/

private lemma neg_one_isOrthogonal {d : ℕ} : IsOrthogonal (-1 : Matrix (Fin d) (Fin d) ℝ) := by simp [IsOrthogonal]

private lemma midpoint_neg_gauge {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) :
    (1 / 2 : ℝ) • W + (1 / 2 : ℝ) • (W * (-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ) = 0 := by
      ext i j
      simp

private lemma midpoint_eval_zero {α : Type*} {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (h : Rep α d)
    (x : α) : netEval ((1 / 2 : ℝ) • W +
      (1 / 2 : ℝ) • (W * (-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ)) h x = 0 := by simp [netEval]

private lemma neg_gauge_eq {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) :
    W * (-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ = -W := by
      ext i j
      simp

private lemma neg_gauge_apply {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (i : Fin k) (j : Fin d) :
    (W - W * (-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ) i j = 2 * W i j := by simp only [neg_gauge_eq, Matrix.sub_apply, Matrix.neg_apply, two_mul, sub_neg_eq_add]

private lemma half_zero (x y : ℝ) (e : y = 2 * x) (h : y = 0) : x = 0 := by exact by linarith

private lemma zero_entry {k d : ℕ} (V : Matrix (Fin k) (Fin d) ℝ) (h : V = 0) (i : Fin k) (j : Fin d) :
    V i j = 0 := by
      subst h
      rfl

private lemma entry_zero_all {k d : ℕ} (W V : Matrix (Fin k) (Fin d) ℝ) (e : ∀ i j, V i j = 2 * W i j)
    (h : V = 0) : ∀ i j, W i j = 0 := by
      intro i
      subst h
      aesop (add safe half_zero)

private lemma eq_zero_of_entries {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (h : ∀ i j, W i j = 0) :
    W = 0 := by
      ext i j
      simp [h]

private lemma entry_zero {k d : ℕ} (W V : Matrix (Fin k) (Fin d) ℝ) (e : ∀ i j, V i j = 2 * W i j)
    (h : V = 0) : W = 0 := by exact eq_zero_of_entries W (entry_zero_all W V e h)

private lemma neg_gauge_entries {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ)
    (h : W - W * (-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ = 0) (i : Fin k) (j : Fin d) : W i j = 0 := by
  exact half_zero _ _ (neg_gauge_apply W i j) (zero_entry _ h i j)

private lemma eq_zero_of_neg_gauge {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ)
    (h : W - W * (-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ = 0) : W = 0 := by exact entry_zero W _ (neg_gauge_apply W) h

private lemma head_ne_zero {α : Type*} {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (h : Rep α d)
    (hne : ∃ x, netEval W h x ≠ 0) : W ≠ 0 := by
      intro h1
      simp_all [netEval]

private lemma absurd_of_ne {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (hn : W ≠ 0) (h : W = 0) : False := by
  exact hn h

private lemma neg_gauge_false {α : Type*} {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (h : Rep α d)
    (hne : ∃ x, netEval W h x ≠ 0)
    (h₀ : W - W * (-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ = 0) : False := by
      (
        obtain ⟨x, hne1⟩ := hne
        exact absurd_of_ne W (head_ne_zero W h ⟨x, hne1⟩) (eq_zero_of_neg_gauge W h₀)
      )

private lemma neg_gauge_ne {α : Type*} {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (h : Rep α d)
    (hne : ∃ x, netEval W h x ≠ 0) : W - W * (-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ ≠ 0 := by apply neg_gauge_false <;> assumption

private lemma sign_eval {α : Type*} {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (h : Rep α d) (x : α) :
    netEval (W * (-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ)
      (fun x => (-1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ h x) x = netEval W h x := by exact netEval_gauge_invariant W h _ neg_one_isOrthogonal x

private lemma sign_kernel {α : Type*} {d : ℕ} (h : Rep α d) (x y : α) :
    repKernel (fun x => (-1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ h x) x y = repKernel h x y := by exact repKernel_gauge_invariant h _ neg_one_isOrthogonal x y

private lemma naive_intro {α : Type*} {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (h : Rep α d)
    (W' : Matrix (Fin k) (Fin d) ℝ) (h' : Rep α d)
    (h₁ : ∀ x, netEval W' h' x = netEval W h x) (h₂ : ∀ x y, repKernel h' x y = repKernel h x y)
    (h₃ : W - W' ≠ 0)
    (h₄ : ∀ (h'' : Rep α d) x, netEval ((1 / 2 : ℝ) • W + (1 / 2 : ℝ) • W') h'' x = 0) :
    ∃ (W' : Matrix (Fin k) (Fin d) ℝ) (h' : Rep α d),
      (∀ x, netEval W' h' x = netEval W h x) ∧ (∀ x y, repKernel h' x y = repKernel h x y) ∧
      W - W' ≠ 0 ∧
      ∀ (h'' : Rep α d) x, netEval ((1 / 2 : ℝ) • W + (1 / 2 : ℝ) • W') h'' x = 0 := by exact ⟨W', h', h₁, h₂, h₃, h₄⟩

private lemma naive_sign {α : Type*} {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ) (h : Rep α d)
    (h₃ : W - W * (-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ ≠ 0)
    (h₄ : ∀ (h'' : Rep α d) x, netEval ((1 / 2 : ℝ) • W +
      (1 / 2 : ℝ) • (W * (-1 : Matrix (Fin d) (Fin d) ℝ)ᵀ)) h'' x = 0) :
    ∃ (W' : Matrix (Fin k) (Fin d) ℝ) (h' : Rep α d),
      (∀ x, netEval W' h' x = netEval W h x) ∧ (∀ x y, repKernel h' x y = repKernel h x y) ∧
      W - W' ≠ 0 ∧
      ∀ (h'' : Rep α d) x, netEval ((1 / 2 : ℝ) • W + (1 / 2 : ℝ) • W') h'' x = 0 := by exact ⟨_, _, sign_eval W h, sign_kernel h, h₃, h₄⟩

/-- **Sign-flip collapse.** Every network with a nonzero output has a gauge copy with the same
function and kernel but different weights, and the midpoint head outputs zero on any backbone. -/
theorem naive_weight_merge_collapse_nogo {α : Type*} {k d : ℕ} (W : Matrix (Fin k) (Fin d) ℝ)
    (h : Rep α d) (hne : ∃ x, netEval W h x ≠ 0) :
    ∃ (W' : Matrix (Fin k) (Fin d) ℝ) (h' : Rep α d),
      (∀ x, netEval W' h' x = netEval W h x) ∧ (∀ x y, repKernel h' x y = repKernel h x y) ∧
      W - W' ≠ 0 ∧
      ∀ (h'' : Rep α d) x, netEval ((1 / 2 : ℝ) • W + (1 / 2 : ℝ) • W') h'' x = 0 := by
        (
          obtain ⟨x, hne1⟩ := hne
          exact ⟨_, _, sign_eval W h, sign_kernel h, neg_gauge_ne W h ⟨x, hne1⟩, midpoint_eval_zero W⟩
        )

/-- Input weights of a concrete ReLU network with two hidden neurons. -/
def swapIn : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]

/-- Output weights of the same network. -/
def swapOut : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]

/-- Input weights after swapping the two neurons. -/
def swapIn' : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Output weights after swapping the two neurons. -/
def swapOut' : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 1]

private lemma swapOut_neg : swapOut' = -swapOut := by simp [swapOut', swapOut]

private lemma midpoint_neg {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) :
    (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (-A) = 0 := by
      ext i j
      simp

private lemma swapOut_midpoint : (1 / 2 : ℝ) • swapOut + (1 / 2 : ℝ) • swapOut' = 0 := by simp only [swapOut_neg, midpoint_neg]

private lemma swapIn_perm : swapIn' = swapIn.submatrix (Equiv.swap 0 1) id := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma swapOut_perm : swapOut' = swapOut.submatrix id (Equiv.swap 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma swap_eval_eq (x : Fin 2 → ℝ) :
    mlpEval swapOut' swapIn' relu x = mlpEval swapOut swapIn relu x := by simp only [swapIn_perm, swapOut_perm, mlpEval_perm_invariant]

private lemma swap_kernel_eq (x y : Fin 2 → ℝ) :
    repKernel (mlpHidden swapIn' relu) x y = repKernel (mlpHidden swapIn relu) x y := by
      rw [swapIn_perm]
      apply mlpHidden_kernel_perm_invariant

private lemma swapIn_one : swapIn = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma hidden_swapIn (x : Fin 2 → ℝ) (i : Fin 2) : mlpHidden swapIn relu x i = relu (x i) := by simp only [mlpHidden, swapIn_one, one_mulVec]

private lemma swapOut_mulVec (v : Fin 2 → ℝ) : (swapOut *ᵥ v) 0 = v 0 - v 1 := by
  rw [swapOut]
  aesop (add safe swapOut)

private lemma relu_values : relu 1 = 1 ∧ relu 0 = 0 := by simp [relu]

private lemma swap_eval_formula (x : Fin 2 → ℝ) :
    mlpEval swapOut swapIn relu x 0 = relu (x 0) - relu (x 1) := by simp only [mlpEval, swapOut_mulVec, hidden_swapIn]

private lemma relu_diff : relu ((![1, 0] : Fin 2 → ℝ) 0) - relu ((![1, 0] : Fin 2 → ℝ) 1) = 1 := by simp [relu]

private lemma swap_eval_value : mlpEval swapOut swapIn relu ![1, 0] 0 = 1 := by simp only [swap_eval_formula, relu_diff]

private lemma ne_zero_of_apply (v : Fin 1 → ℝ) (h : v 0 = 1) : v ≠ 0 := by
  intro h1
  subst h1
  norm_num at *

private lemma swap_eval_witness : mlpEval swapOut swapIn relu ![1, 0] ≠ 0 := by exact ne_zero_of_apply _ swap_eval_value

private lemma swap_midpoint_eval (x : Fin 2 → ℝ) :
    mlpEval ((1 / 2 : ℝ) • swapOut + (1 / 2 : ℝ) • swapOut')
      ((1 / 2 : ℝ) • swapIn + (1 / 2 : ℝ) • swapIn') relu x = 0 := by simp only [swapOut_midpoint, mlpEval, zero_mulVec]

private lemma ne_of_zero_of_ne (a b : Fin 1 → ℝ) (ha : a = 0) (hb : b ≠ 0) : a ≠ b := by
  intro h
  subst ha
  subst h
  exact hb (Eq.refl 0)

private lemma swap_midpoint_ne :
    mlpEval ((1 / 2 : ℝ) • swapOut + (1 / 2 : ℝ) • swapOut')
      ((1 / 2 : ℝ) • swapIn + (1 / 2 : ℝ) • swapIn') relu ![1, 0] ≠
        mlpEval swapOut swapIn relu ![1, 0] := by exact ne_of_zero_of_ne _ _ (swap_midpoint_eval _) swap_eval_witness

/-- **ReLU neuron swap.** Two networks with equal functions and equal hidden kernels whose weight
midpoint computes a different function, namely zero. -/
theorem relu_neuron_swap_merge_nogo :
    (∀ x, mlpEval swapOut' swapIn' relu x = mlpEval swapOut swapIn relu x) ∧
      (∀ x y, repKernel (mlpHidden swapIn' relu) x y = repKernel (mlpHidden swapIn relu) x y) ∧
      (∀ x, mlpEval ((1 / 2 : ℝ) • swapOut + (1 / 2 : ℝ) • swapOut')
        ((1 / 2 : ℝ) • swapIn + (1 / 2 : ℝ) • swapIn') relu x = 0) ∧
      ∃ x, mlpEval ((1 / 2 : ℝ) • swapOut + (1 / 2 : ℝ) • swapOut')
        ((1 / 2 : ℝ) • swapIn + (1 / 2 : ℝ) • swapIn') relu x ≠ mlpEval swapOut swapIn relu x := by
  exact ⟨swap_eval_eq, swap_kernel_eq, swap_midpoint_eval, _, swap_midpoint_ne⟩

/-! ### Canonical frame (`theta`) and merged experts (`hive`) -/

/-- Head of model 2 transported into the frame of model 1. -/
def alignedHead {k d : ℕ} (W₂ : Matrix (Fin k) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin k) (Fin d) ℝ := W₂ * Q

private lemma mul_featureMatrix_apply {α : Type*} {k d : ℕ} (h : Rep α d) (a : Fin d → α)
    (M : Matrix (Fin k) (Fin d) ℝ) (i : Fin k) (j : Fin d) :
    (M * (featureMatrix h a)ᵀ) i j = (M *ᵥ h (a j)) i := by rfl

private lemma mul_featureMatrix_entry {α : Type*} {k d : ℕ} (h : Rep α d) (a : Fin d → α)
    (M N : Matrix (Fin k) (Fin d) ℝ) (hMN : ∀ i, M *ᵥ h (a i) = N *ᵥ h (a i)) (i : Fin k)
    (j : Fin d) : (M * (featureMatrix h a)ᵀ) i j = (N * (featureMatrix h a)ᵀ) i j := by
      rw [mul_featureMatrix_apply]
      aesop (add safe mul_featureMatrix_apply)

private lemma mul_featureMatrix_transpose {α : Type*} {k d : ℕ} (h : Rep α d) (a : Fin d → α)
    (M N : Matrix (Fin k) (Fin d) ℝ) (hMN : ∀ i, M *ᵥ h (a i) = N *ᵥ h (a i)) :
    M * (featureMatrix h a)ᵀ = N * (featureMatrix h a)ᵀ := by aesop (add safe PlatonicRep.ThetaWeightSpace.mul_featureMatrix_entry)

private lemma cancel_right {k d : ℕ} (M N : Matrix (Fin k) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (hB : IsUnit B.det) (h : M * B = N * B) : M = N := by
      have hi : IsUnit B.det := by assumption
      have hc := congrArg (fun M => M * B⁻¹) h
      simp only [Matrix.mul_assoc, mul_nonsing_inv _ hi, Matrix.mul_one, Matrix.zero_mul, Matrix.one_mul] at hc
      exact hc

private lemma isUnit_det_transpose_of {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (hF : IsUnit F.det) :
    IsUnit Fᵀ.det := by aesop (add safe Matrix.det_transpose)

private lemma head_eq_of_anchors {α : Type*} {k d : ℕ} (h : Rep α d) (a : Fin d → α)
    (hF : IsUnit (featureMatrix h a).det) (M N : Matrix (Fin k) (Fin d) ℝ)
    (hMN : ∀ i, M *ᵥ h (a i) = N *ᵥ h (a i)) : M = N := by exact cancel_right M N _ (isUnit_det_transpose_of _ hF) (mul_featureMatrix_transpose h a M N hMN)

private lemma netEval_alignedHead {α : Type*} {k d : ℕ} (W₂ : Matrix (Fin k) (Fin d) ℝ) (h₁ h₂ : Rep α d)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hh : ∀ x, h₂ x = Q *ᵥ h₁ x) (x : α) :
    netEval (alignedHead W₂ Q) h₁ x = netEval W₂ h₂ x := by
      simp only [netEval]
      aesop (add safe netEval)

private lemma aligned_eval {α : Type*} {k d : ℕ} (W₁ W₂ : Matrix (Fin k) (Fin d) ℝ)
    (h₁ h₂ : Rep α d) (Q : Matrix (Fin d) (Fin d) ℝ) (hh : ∀ x, h₂ x = Q *ᵥ h₁ x)
    (heq : ∀ x, netEval W₁ h₁ x = netEval W₂ h₂ x) (x : α) :
    netEval (alignedHead W₂ Q) h₁ x = netEval W₁ h₁ x := by aesop (add safe netEval_alignedHead)

private lemma aligned_anchor {α : Type*} {k d : ℕ} (W₁ W₂ : Matrix (Fin k) (Fin d) ℝ)
    (h₁ h₂ : Rep α d) (Q : Matrix (Fin d) (Fin d) ℝ) (hh : ∀ x, h₂ x = Q *ᵥ h₁ x)
    (heq : ∀ x, netEval W₁ h₁ x = netEval W₂ h₂ x) (x : α) :
    alignedHead W₂ Q *ᵥ h₁ x = W₁ *ᵥ h₁ x := by exact aligned_eval W₁ W₂ h₁ h₂ Q hh heq x

private lemma aligned_anchor_all {α : Type*} {k d : ℕ} (W₁ W₂ : Matrix (Fin k) (Fin d) ℝ)
    (h₁ h₂ : Rep α d) (Q : Matrix (Fin d) (Fin d) ℝ) (hh : ∀ x, h₂ x = Q *ᵥ h₁ x)
    (heq : ∀ x, netEval W₁ h₁ x = netEval W₂ h₂ x) (a : Fin d → α) :
    ∀ i, alignedHead W₂ Q *ᵥ h₁ (a i) = W₁ *ᵥ h₁ (a i) := by
      (
        intro i
        exact aligned_anchor W₁ W₂ h₁ h₂ Q hh heq _
      )

/-- **Zero quotient distance.** Equal functions on aligned backbones with spanning features have
identical heads after transport into the common frame. -/
theorem theta_canonical_head_unique {α : Type*} {k d : ℕ} (W₁ W₂ : Matrix (Fin k) (Fin d) ℝ)
    (h₁ h₂ : Rep α d) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : IsOrthogonal Q)
    (hh : ∀ x, h₂ x = Q *ᵥ h₁ x) (a : Fin d → α) (hF : IsUnit (featureMatrix h₁ a).det)
    (heq : ∀ x, netEval W₁ h₁ x = netEval W₂ h₂ x) : alignedHead W₂ Q = W₁ := by exact head_eq_of_anchors h₁ a hF _ W₁ (aligned_anchor_all W₁ W₂ h₁ h₂ Q hh heq a)

private lemma aligned_one_ne : alignedHead (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ≠ 0 := by simp [alignedHead]

private lemma eval_zero_backbone (W V : Matrix (Fin 1) (Fin 1) ℝ) (x : ℝ) :
    netEval W (fun _ => 0) x = netEval V (fun _ => 0) x := by simp only [netEval, mulVec_zero]

/-- **Spanning is necessary.** On a degenerate backbone, equal functions can keep different
canonical heads. -/
theorem canonical_head_needs_spanning_nogo :
    ∃ (W₁ W₂ : Matrix (Fin 1) (Fin 1) ℝ) (h : Rep ℝ 1),
      (∀ x, netEval W₁ h x = netEval W₂ h x) ∧ alignedHead W₂ 1 ≠ W₁ := by exact ⟨_, _, _, eval_zero_backbone _ _, aligned_one_ne⟩

private lemma netEval_combination {α : Type*} {k d : ℕ} (A B : Matrix (Fin k) (Fin d) ℝ) (h : Rep α d)
    (s t : ℝ) (x : α) :
    netEval (s • A + t • B) h x = s • netEval A h x + t • netEval B h x := by simp only [netEval, add_mulVec, smul_mulVec]

private lemma merge_of_eval {α : Type*} {k d : ℕ} (A B : Matrix (Fin k) (Fin d) ℝ) (h : Rep α d)
    (s t : ℝ) (x : α) (y : Fin k → ℝ) (e : netEval B h x = y) :
    netEval (s • A + t • B) h x = s • netEval A h x + t • y := by aesop (add safe netEval_combination)

/-- **Single-backbone expert merging.** One merged head on backbone 1 equals the weighted output
ensemble of both experts. -/
theorem hive_single_backbone_merge {α : Type*} {k d : ℕ} (W₁ W₂ : Matrix (Fin k) (Fin d) ℝ)
    (h₁ h₂ : Rep α d) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : IsOrthogonal Q)
    (hh : ∀ x, h₂ x = Q *ᵥ h₁ x) (t : ℝ) (x : α) :
    netEval ((1 - t) • W₁ + t • alignedHead W₂ Q) h₁ x =
      (1 - t) • netEval W₁ h₁ x + t • netEval W₂ h₂ x := by exact merge_of_eval W₁ _ h₁ _ t x _ (netEval_alignedHead W₂ h₁ h₂ Q hh x)

end PlatonicRep.ThetaWeightSpace
