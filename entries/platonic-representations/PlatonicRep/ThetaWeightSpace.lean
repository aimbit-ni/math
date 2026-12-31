-- SPDX-License-Identifier: MIT
import PlatonicRep.Basic

/-!
# Weight-space gauge quotients (`theta`) and canonical expert merging (`hive`)

Permutations of hidden neurons and orthogonal changes of the hidden frame leave function and kernel
unchanged, but averaging raw weights across such copies can give the zero function. Transport into
a common frame makes heads comparable and lets two experts share one backbone.
-/

open Matrix

namespace PlatonicRep.ThetaWeightSpace

export PlatonicRep (Rep l2norm repKernel IsOrthogonal featureMatrix)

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
  fin_cases i; fin_cases j <;> rfl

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

/-- Head of model 2 transported into the frame of model 1. The hidden dimensions may differ. -/
def alignedHead {k d e : ℕ} (W₂ : Matrix (Fin k) (Fin e) ℝ) (Q : Matrix (Fin e) (Fin d) ℝ) :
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
      simp only [Matrix.mul_assoc, mul_nonsing_inv _ hi, Matrix.mul_one] at hc
      exact hc

private lemma isUnit_det_transpose_of {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (hF : IsUnit F.det) :
    IsUnit Fᵀ.det := by aesop (add safe Matrix.det_transpose)

private lemma head_eq_of_anchors {α : Type*} {k d : ℕ} (h : Rep α d) (a : Fin d → α)
    (hF : IsUnit (featureMatrix h a).det) (M N : Matrix (Fin k) (Fin d) ℝ)
    (hMN : ∀ i, M *ᵥ h (a i) = N *ᵥ h (a i)) : M = N := by exact cancel_right M N _ (isUnit_det_transpose_of _ hF) (mul_featureMatrix_transpose h a M N hMN)

private lemma netEval_alignedHead {α : Type*} {k d e : ℕ} (W₂ : Matrix (Fin k) (Fin e) ℝ) (h₁ : Rep α d) (h₂ : Rep α e)
    (Q : Matrix (Fin e) (Fin d) ℝ) (hh : ∀ x, h₂ x = Q *ᵥ h₁ x) (x : α) :
    netEval (alignedHead W₂ Q) h₁ x = netEval W₂ h₂ x := by
      simp only [netEval]
      aesop (add safe netEval)

private lemma aligned_eval {α : Type*} {k d e : ℕ} (W₁ : Matrix (Fin k) (Fin d) ℝ) (W₂ : Matrix (Fin k) (Fin e) ℝ)
    (h₁ : Rep α d) (h₂ : Rep α e) (Q : Matrix (Fin e) (Fin d) ℝ) (hh : ∀ x, h₂ x = Q *ᵥ h₁ x)
    (heq : ∀ x, netEval W₁ h₁ x = netEval W₂ h₂ x) (x : α) :
    netEval (alignedHead W₂ Q) h₁ x = netEval W₁ h₁ x := by aesop (add safe netEval_alignedHead)

private lemma aligned_anchor {α : Type*} {k d e : ℕ} (W₁ : Matrix (Fin k) (Fin d) ℝ) (W₂ : Matrix (Fin k) (Fin e) ℝ)
    (h₁ : Rep α d) (h₂ : Rep α e) (Q : Matrix (Fin e) (Fin d) ℝ) (hh : ∀ x, h₂ x = Q *ᵥ h₁ x)
    (heq : ∀ x, netEval W₁ h₁ x = netEval W₂ h₂ x) (x : α) :
    alignedHead W₂ Q *ᵥ h₁ x = W₁ *ᵥ h₁ x := by exact aligned_eval W₁ W₂ h₁ h₂ Q hh heq x

private lemma aligned_anchor_all {α : Type*} {k d e : ℕ} (W₁ : Matrix (Fin k) (Fin d) ℝ) (W₂ : Matrix (Fin k) (Fin e) ℝ)
    (h₁ : Rep α d) (h₂ : Rep α e) (Q : Matrix (Fin e) (Fin d) ℝ) (hh : ∀ x, h₂ x = Q *ᵥ h₁ x)
    (heq : ∀ x, netEval W₁ h₁ x = netEval W₂ h₂ x) (a : Fin d → α) :
    ∀ i, alignedHead W₂ Q *ᵥ h₁ (a i) = W₁ *ᵥ h₁ (a i) := by
      (
        intro i
        exact aligned_anchor W₁ W₂ h₁ h₂ Q hh heq _
      )

/-- **Zero quotient distance.** Equal functions on aligned backbones with spanning features have
identical heads after transport into the common frame. The aligning matrix `Q` is arbitrary. An
orthogonal gauge is a special case. -/
theorem theta_canonical_head_unique {α : Type*} {k d e : ℕ}
    (W₁ : Matrix (Fin k) (Fin d) ℝ) (W₂ : Matrix (Fin k) (Fin e) ℝ)
    (h₁ : Rep α d) (h₂ : Rep α e) (Q : Matrix (Fin e) (Fin d) ℝ)
    (hh : ∀ x, h₂ x = Q *ᵥ h₁ x) (a : Fin d → α) (hF : IsUnit (featureMatrix h₁ a).det)
    (heq : ∀ x, netEval W₁ h₁ x = netEval W₂ h₂ x) : alignedHead W₂ Q = W₁ := by exact head_eq_of_anchors h₁ a hF _ W₁ (aligned_anchor_all W₁ W₂ h₁ h₂ Q hh heq a)

private lemma aligned_one_ne : alignedHead (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := by simp [alignedHead]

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
ensemble of both experts. This holds for every aligning matrix `Q`, orthogonal or not. -/
theorem hive_single_backbone_merge {α : Type*} {k d e : ℕ}
    (W₁ : Matrix (Fin k) (Fin d) ℝ) (W₂ : Matrix (Fin k) (Fin e) ℝ)
    (h₁ : Rep α d) (h₂ : Rep α e) (Q : Matrix (Fin e) (Fin d) ℝ)
    (hh : ∀ x, h₂ x = Q *ᵥ h₁ x) (t : ℝ) (x : α) :
    netEval ((1 - t) • W₁ + t • alignedHead W₂ Q) h₁ x =
      (1 - t) • netEval W₁ h₁ x + t • netEval W₂ h₂ x := by exact merge_of_eval W₁ _ h₁ _ t x _ (netEval_alignedHead W₂ h₁ h₂ Q hh x)

/-! ### Gated blocks: the gauge group of `SwiGLU` -/

/-- A gated feed-forward block. Hidden neuron `i` has the value `act (Wgate x)ᵢ * (Wup x)ᵢ`. With
the activation `SiLU` this is the `SwiGLU` block. -/
def swigluEval {o m d : ℕ} (act : ℝ → ℝ) (Wgate Wup : Matrix (Fin m) (Fin d) ℝ)
    (Wdown : Matrix (Fin o) (Fin m) ℝ) (x : Fin d → ℝ) : Fin o → ℝ :=
  Wdown *ᵥ (fun i => act ((Wgate *ᵥ x) i) * (Wup *ᵥ x) i)

/-- Hidden values of a gated block. -/
def swigluHidden {m d : ℕ} (act : ℝ → ℝ) (Wgate Wup : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) :
    Fin m → ℝ := fun i => act ((Wgate *ᵥ x) i) * (Wup *ᵥ x) i

private lemma swigluEval_eq_hidden {o m d : ℕ} (act : ℝ → ℝ) (Wgate Wup : Matrix (Fin m) (Fin d) ℝ)
    (Wdown : Matrix (Fin o) (Fin m) ℝ) (x : Fin d → ℝ) :
    swigluEval act Wgate Wup Wdown x = Wdown *ᵥ swigluHidden act Wgate Wup x := by
      funext x1
      rfl

private lemma submatrix_mulVec_apply {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (σ : Equiv.Perm (Fin m)) (x : Fin d → ℝ) (i : Fin m) :
    (A.submatrix σ id *ᵥ x) i = (A *ᵥ x) (σ i) := by rfl

private lemma diagonal_mul_mulVec {m d : ℕ} (c : Fin m → ℝ) (A : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) :
    (Matrix.diagonal c * A) *ᵥ x = Matrix.diagonal c *ᵥ (A *ᵥ x) := by exact (mulVec_mulVec x _ A).symm

private lemma mulVec_diagonal_apply {m : ℕ} (c v : Fin m → ℝ) (i : Fin m) : (Matrix.diagonal c *ᵥ v) i = c i * v i := by exact mulVec_diagonal c v i

private lemma diagonal_mul_mulVec_apply {m d : ℕ} (c : Fin m → ℝ) (A : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (i : Fin m) :
    ((Matrix.diagonal c * A) *ᵥ x) i = c i * (A *ᵥ x) i := by simp only [diagonal_mul_mulVec, mulVec_diagonal_apply]

private lemma diagonal_mulVec_fun {m : ℕ} (e v : Fin m → ℝ) :
    Matrix.diagonal e *ᵥ v = fun i => e i * v i := by aesop (add safe mulVec_diagonal)

private lemma mul_diagonal_assoc {o m : ℕ} (A : Matrix (Fin o) (Fin m) ℝ) (e v : Fin m → ℝ) :
    (A * Matrix.diagonal e) *ᵥ v = A *ᵥ (Matrix.diagonal e *ᵥ v) := by simp only [mulVec_mulVec]

private lemma mul_diagonal_mulVec {o m : ℕ} (A : Matrix (Fin o) (Fin m) ℝ) (e v : Fin m → ℝ) :
    (A * Matrix.diagonal e) *ᵥ v = A *ᵥ (fun i => e i * v i) := by simp only [mul_diagonal_assoc, diagonal_mulVec_fun]

private lemma submatrix_mulVec_comp {o m : ℕ} (A : Matrix (Fin o) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) (v : Fin m → ℝ) :
    A.submatrix id σ *ᵥ (fun i => v (σ i)) = A *ᵥ v := by exact mulVec_perm A σ v

private lemma scaled_up_apply {m d : ℕ} (c : Fin m → ℝ) (A : Matrix (Fin m) (Fin d) ℝ)
    (σ : Equiv.Perm (Fin m)) (x : Fin d → ℝ) (i : Fin m) :
    ((Matrix.diagonal c * A.submatrix σ id) *ᵥ x) i = c i * (A *ᵥ x) (σ i) := by exact diagonal_mul_mulVec_apply c _ x i

private lemma gauge_scalar_cancel (c a u a' w : ℝ) (hc : c ≠ 0) (ha : a' = a) (hw : w = c * u) :
    c⁻¹ * (a' * w) = a * u := by linear_combination c⁻¹ * w * ha + c⁻¹ * a * hw + a * u * mul_inv_cancel₀ (show c ≠ 0 from hc)

private lemma act_submatrix {m d : ℕ} (act : ℝ → ℝ) (A : Matrix (Fin m) (Fin d) ℝ)
    (σ : Equiv.Perm (Fin m)) (x : Fin d → ℝ) (i : Fin m) :
    act ((A.submatrix σ id *ᵥ x) i) = act ((A *ᵥ x) (σ i)) := by simp [submatrix_mulVec_apply]

private lemma swiglu_hidden_gauge {m d : ℕ} (act : ℝ → ℝ) (Wgate Wup : Matrix (Fin m) (Fin d) ℝ)
    (σ : Equiv.Perm (Fin m)) (c : Fin m → ℝ) (hc : ∀ i, c i ≠ 0) (x : Fin d → ℝ) (i : Fin m) :
    (c i)⁻¹ * swigluHidden act (Wgate.submatrix σ id) (Matrix.diagonal c * Wup.submatrix σ id) x i =
      swigluHidden act Wgate Wup x (σ i) := by exact gauge_scalar_cancel _ _ _ _ _ (hc i) (act_submatrix act Wgate σ x i) (scaled_up_apply c Wup σ x i)

private lemma swiglu_hidden_gauge_fun {m d : ℕ} (act : ℝ → ℝ)
    (Wgate Wup : Matrix (Fin m) (Fin d) ℝ) (σ : Equiv.Perm (Fin m)) (c : Fin m → ℝ)
    (hc : ∀ i, c i ≠ 0) (x : Fin d → ℝ) :
    (fun i => (c i)⁻¹ *
        swigluHidden act (Wgate.submatrix σ id) (Matrix.diagonal c * Wup.submatrix σ id) x i) =
      fun i => swigluHidden act Wgate Wup x (σ i) := by exact funext (swiglu_hidden_gauge act Wgate Wup σ c hc x)

private lemma mulVec_congr {o m : ℕ} (A : Matrix (Fin o) (Fin m) ℝ) (u v : Fin m → ℝ) (h : u = v) :
    A *ᵥ u = A *ᵥ v := by
      funext x
      simp [h]

private lemma eq_trans_three {V : Type*} {a b c d : V} (h1 : a = b) (h2 : b = c) (h3 : c = d) :
    a = d := by exact Eq.trans (Eq.trans h1 h2) h3

private lemma gauge_down {o m : ℕ} (A : Matrix (Fin o) (Fin m) ℝ) (σ : Equiv.Perm (Fin m))
    (e h h' : Fin m → ℝ) (hh : (fun i => e i * h' i) = fun i => h (σ i)) :
    (A.submatrix id σ * Matrix.diagonal e) *ᵥ h' = A *ᵥ h := by exact eq_trans_three (mul_diagonal_mulVec _ e h') (mulVec_congr _ _ _ hh) (submatrix_mulVec_comp A σ h)

private lemma gauged_hidden_eq {m d : ℕ} (act : ℝ → ℝ) (Wgate Wup : Matrix (Fin m) (Fin d) ℝ)
    (σ : Equiv.Perm (Fin m)) (c : Fin m → ℝ) (hc : ∀ i, c i ≠ 0) (x : Fin d → ℝ) {o : ℕ}
    (Wdown : Matrix (Fin o) (Fin m) ℝ) :
    (Wdown.submatrix id σ * Matrix.diagonal (fun i => (c i)⁻¹)) *ᵥ
        swigluHidden act (Wgate.submatrix σ id) (Matrix.diagonal c * Wup.submatrix σ id) x =
      Wdown *ᵥ swigluHidden act Wgate Wup x := by exact gauge_down Wdown σ _ _ _ (swiglu_hidden_gauge_fun act Wgate Wup σ c hc x)

/-- **Gauge invariance of a gated block.** Permute the hidden neurons by `σ`, rescale the rows of
`Wup` by nonzero factors `cᵢ` and the columns of `Wdown` by `cᵢ⁻¹`. The function of the block does
not change, for every activation. -/
theorem swigluEval_perm_diag_invariant {o m d : ℕ} (act : ℝ → ℝ)
    (Wgate Wup : Matrix (Fin m) (Fin d) ℝ) (Wdown : Matrix (Fin o) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) (c : Fin m → ℝ) (hc : ∀ i, c i ≠ 0) (x : Fin d → ℝ) :
    swigluEval act (Wgate.submatrix σ id) (Matrix.diagonal c * Wup.submatrix σ id)
        (Wdown.submatrix id σ * Matrix.diagonal (fun i => (c i)⁻¹)) x =
      swigluEval act Wgate Wup Wdown x := by exact gauged_hidden_eq act Wgate Wup σ c hc x Wdown

private lemma swigluHidden_up_zero {m d : ℕ} (act : ℝ → ℝ) (Wgate : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) : swigluHidden act Wgate 0 x = 0 := by
      funext x1
      simp [swigluHidden]

private lemma swigluEval_up_zero {o m d : ℕ} (act : ℝ → ℝ) (Wgate : Matrix (Fin m) (Fin d) ℝ)
    (Wdown : Matrix (Fin o) (Fin m) ℝ) (x : Fin d → ℝ) :
    swigluEval act Wgate 0 Wdown x = 0 := by simp only [swigluEval_eq_hidden, swigluHidden_up_zero, mulVec_zero]

private lemma swiglu_up_midpoint {m d : ℕ} (c : Fin m → ℝ) (A : Matrix (Fin m) (Fin d) ℝ) :
    (1 / 2 : ℝ) • (Matrix.diagonal c * A) + (1 / 2 : ℝ) • (Matrix.diagonal (fun i => -c i) * A) =
      0 := by
        ext i j
        simp

private lemma swigluEval_of_up_zero {o m d : ℕ} (act : ℝ → ℝ) (Wgate U : Matrix (Fin m) (Fin d) ℝ)
    (Wdown : Matrix (Fin o) (Fin m) ℝ) (x : Fin d → ℝ) (hU : U = 0) :
    swigluEval act Wgate U Wdown x = 0 := by
      subst hU
      apply swigluEval_up_zero

/-- **Opposite gauge copies cancel.** Take the copies of a block that the scalings `c` and `-c`
produce. Both compute the same function by `swigluEval_perm_diag_invariant` if no `cᵢ` is zero. The
midpoint of their weights outputs zero on every input, although the gate matrix is shared. -/
theorem swiglu_opposite_gauge_midpoint_zero {o m d : ℕ} (act : ℝ → ℝ)
    (Wgate Wup : Matrix (Fin m) (Fin d) ℝ) (Wdown : Matrix (Fin o) (Fin m) ℝ) (c : Fin m → ℝ)
    (x : Fin d → ℝ) :
    swigluEval act Wgate
        ((1 / 2 : ℝ) • (Matrix.diagonal c * Wup) +
          (1 / 2 : ℝ) • (Matrix.diagonal (fun i => -c i) * Wup))
        ((1 / 2 : ℝ) • (Wdown * Matrix.diagonal (fun i => (c i)⁻¹)) +
          (1 / 2 : ℝ) • (Wdown * Matrix.diagonal (fun i => (-c i)⁻¹))) x = 0 := by exact swigluEval_of_up_zero act Wgate _ _ x (swiglu_up_midpoint c Wup)

/-- Common gate weights of two concrete gated blocks with two hidden neurons. -/
def gaugeGate : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]

/-- Up weights after the scaling `(1, -1)` of the block whose weights are all `1`. -/
def gaugeUp : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]

/-- Down weights after the scaling `(1, -1)`. -/
def gaugeDown : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]

/-- Up weights after the opposite scaling `(-1, 1)`. -/
def gaugeUp' : Matrix (Fin 2) (Fin 1) ℝ := !![-1; 1]

/-- Down weights after the opposite scaling `(-1, 1)`. -/
def gaugeDown' : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 1]

private lemma gaugeGate_apply_zero (x : Fin 1 → ℝ) : (gaugeGate *ᵥ x) 0 = x 0 := by
  rw [gaugeGate]
  simp [dotProduct]

private lemma gaugeGate_apply_one (x : Fin 1 → ℝ) : (gaugeGate *ᵥ x) 1 = x 0 := by
  rw [gaugeGate]
  simp [dotProduct]

private lemma gaugeUp_apply_zero (x : Fin 1 → ℝ) : (gaugeUp *ᵥ x) 0 = x 0 := by
  rw [gaugeUp]
  simp [dotProduct]

private lemma gaugeUp_apply_one (x : Fin 1 → ℝ) : (gaugeUp *ᵥ x) 1 = -x 0 := by
  rw [gaugeUp]
  simp [dotProduct]

private lemma gaugeUp'_apply_zero (x : Fin 1 → ℝ) : (gaugeUp' *ᵥ x) 0 = -x 0 := by
  rw [gaugeUp']
  simp [dotProduct]

private lemma gaugeUp'_apply_one (x : Fin 1 → ℝ) : (gaugeUp' *ᵥ x) 1 = x 0 := by
  rw [gaugeUp']
  simp [dotProduct]

private lemma gaugeDown_apply (v : Fin 2 → ℝ) (i : Fin 1) : (gaugeDown *ᵥ v) i = v 0 - v 1 := by
  rw [gaugeDown]
  aesop (add safe gaugeDown)

private lemma gaugeDown'_apply (v : Fin 2 → ℝ) (i : Fin 1) : (gaugeDown' *ᵥ v) i = -v 0 + v 1 := by
  rw [gaugeDown']
  simp [dotProduct]

private lemma gauge_eval_split (act : ℝ → ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    swigluEval act gaugeGate gaugeUp gaugeDown x i =
      act ((gaugeGate *ᵥ x) 0) * (gaugeUp *ᵥ x) 0 - act ((gaugeGate *ᵥ x) 1) * (gaugeUp *ᵥ x) 1 := by exact gaugeDown_apply _ i

private lemma gauge_ring (a y : ℝ) : a * y - a * -y = 2 * (a * y) := by exact by linarith

private lemma gauge_eval_apply (act : ℝ → ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    swigluEval act gaugeGate gaugeUp gaugeDown x i = 2 * (act (x 0) * x 0) := by simp only [gauge_eval_split, gaugeGate_apply_zero, gaugeGate_apply_one, gaugeUp_apply_zero, gaugeUp_apply_one, gauge_ring]

private lemma gauge_eval'_split (act : ℝ → ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    swigluEval act gaugeGate gaugeUp' gaugeDown' x i =
      -(act ((gaugeGate *ᵥ x) 0) * (gaugeUp' *ᵥ x) 0) + act ((gaugeGate *ᵥ x) 1) * (gaugeUp' *ᵥ x) 1 := by exact gaugeDown'_apply _ i

private lemma gauge_ring' (a y : ℝ) : -(a * -y) + a * y = 2 * (a * y) := by exact by linarith

private lemma gauge_eval'_apply (act : ℝ → ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    swigluEval act gaugeGate gaugeUp' gaugeDown' x i = 2 * (act (x 0) * x 0) := by simp only [gauge_eval'_split, gaugeGate_apply_zero, gaugeGate_apply_one, gaugeUp'_apply_zero, gaugeUp'_apply_one, gauge_ring']

private lemma gauge_eval (act : ℝ → ℝ) (x : Fin 1 → ℝ) :
    swigluEval act gaugeGate gaugeUp gaugeDown x = fun _ => 2 * (act (x 0) * x 0) := by exact funext (gauge_eval_apply act x)

private lemma gauge_eval' (act : ℝ → ℝ) (x : Fin 1 → ℝ) :
    swigluEval act gaugeGate gaugeUp' gaugeDown' x = fun _ => 2 * (act (x 0) * x 0) := by exact funext (gauge_eval'_apply act x)

private lemma gauge_up_midpoint_zero : ((1 / 2 : ℝ) • gaugeUp + (1 / 2 : ℝ) • gaugeUp') 0 0 = 0 := by
  rw [gaugeUp]
  simp [gaugeUp']

private lemma gauge_up_midpoint_one : ((1 / 2 : ℝ) • gaugeUp + (1 / 2 : ℝ) • gaugeUp') 1 0 = 0 := by
  rw [gaugeUp]
  simp [gaugeUp']

private lemma matrix_two_one_ext (A : Matrix (Fin 2) (Fin 1) ℝ) (h0 : A 0 0 = 0) (h1 : A 1 0 = 0) :
    A = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> assumption

private lemma gauge_up_midpoint : (1 / 2 : ℝ) • gaugeUp + (1 / 2 : ℝ) • gaugeUp' = 0 := by exact matrix_two_one_ext _ gauge_up_midpoint_zero gauge_up_midpoint_one

private lemma ne_zero_of_value (v : Fin 1 → ℝ) (h : v 0 ≠ 0) : v ≠ 0 := by aesop (add safe congrFun)

private lemma two_mul_ne (s : ℝ) (hs : s ≠ 0) : 2 * s ≠ 0 := by exact fun h => hs (by linarith)

private lemma ne_of_eq_of_ne_zero {a b : ℝ} (h : a = b) (hb : b ≠ 0) : a ≠ 0 := by exact fun h1 => hb (by linarith)

private lemma gauge_value_ne (act : ℝ → ℝ) (t : ℝ) (ht : act t * t ≠ 0) :
    swigluEval act gaugeGate gaugeUp gaugeDown (fun _ => t) 0 ≠ 0 := by exact ne_of_eq_of_ne_zero (gauge_eval_apply act _ _) (two_mul_ne _ ht)

private lemma gauge_eval_ne (act : ℝ → ℝ) (t : ℝ) (ht : act t * t ≠ 0) :
    swigluEval act gaugeGate gaugeUp gaugeDown (fun _ => t) ≠ 0 := by exact ne_zero_of_value _ (gauge_value_ne act t ht)

private lemma gauge_functions_eq (act : ℝ → ℝ) (x : Fin 1 → ℝ) :
    swigluEval act gaugeGate gaugeUp' gaugeDown' x =
      swigluEval act gaugeGate gaugeUp gaugeDown x := by simp only [gauge_eval, gauge_eval', Eq.trans]

private lemma gauge_midpoint_eval (act : ℝ → ℝ) (x : Fin 1 → ℝ) :
    swigluEval act gaugeGate ((1 / 2 : ℝ) • gaugeUp + (1 / 2 : ℝ) • gaugeUp')
        ((1 / 2 : ℝ) • gaugeDown + (1 / 2 : ℝ) • gaugeDown') x = 0 := by exact swigluEval_of_up_zero act _ _ _ x gauge_up_midpoint

private lemma gauge_eval_exists (act : ℝ → ℝ) (t : ℝ) (ht : act t * t ≠ 0) :
    ∃ x, swigluEval act gaugeGate gaugeUp gaugeDown x ≠ 0 := by exact ⟨_, gauge_eval_ne act t ht⟩

/-- **Midpoint collapse of gated blocks.** The scalings `(1, -1)` and `(-1, 1)` of one block give
two blocks with the same gate weights and the same function. The block with averaged weights
outputs zero on every input. The hypothesis on `t` only excludes activations for which the original
function is zero as well, and it holds for ReLU, SiLU and GELU at `t = 1`. -/
theorem swiglu_diag_gauge_midpoint_collapse_nogo (act : ℝ → ℝ) (t : ℝ) (ht : act t * t ≠ 0) :
    (∀ x, swigluEval act gaugeGate gaugeUp' gaugeDown' x =
        swigluEval act gaugeGate gaugeUp gaugeDown x) ∧
      (∀ x, swigluEval act gaugeGate ((1 / 2 : ℝ) • gaugeUp + (1 / 2 : ℝ) • gaugeUp')
        ((1 / 2 : ℝ) • gaugeDown + (1 / 2 : ℝ) • gaugeDown') x = 0) ∧
      ∃ x, swigluEval act gaugeGate gaugeUp gaugeDown x ≠ 0 := by exact ⟨gauge_functions_eq act, gauge_midpoint_eval act, gauge_eval_exists act t ht⟩

/-! ### Several adapters on one shared frozen gated block -/

/-- The output of a gated block with fixed gate values `g`, as a bilinear form in the pair of down
and up weights. -/
def gatedForm {o m d : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ) (D : Matrix (Fin o) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) : Fin o → ℝ := D *ᵥ (fun i => g i * (U *ᵥ x) i)

/-- Gate values of a block at the input `x`. -/
def gateValues {m d : ℕ} (act : ℝ → ℝ) (Wgate : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) :
    Fin m → ℝ := fun i => act ((Wgate *ᵥ x) i)

private lemma gatedForm_add_left {o m d : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (D D' : Matrix (Fin o) (Fin m) ℝ) (U : Matrix (Fin m) (Fin d) ℝ) :
    gatedForm g x (D + D') U = gatedForm g x D U + gatedForm g x D' U := by exact add_mulVec D D' _

private lemma gated_add {m d : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ) (U U' : Matrix (Fin m) (Fin d) ℝ) :
    (fun i => g i * ((U + U') *ᵥ x) i) =
      (fun i => g i * (U *ᵥ x) i) + fun i => g i * (U' *ᵥ x) i := by
        rw [add_mulVec]
        apply mul_add

private lemma gatedForm_add_right {o m d : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (D : Matrix (Fin o) (Fin m) ℝ) (U U' : Matrix (Fin m) (Fin d) ℝ) :
    gatedForm g x D (U + U') = gatedForm g x D U + gatedForm g x D U' := by simp only [gatedForm, gated_add, mulVec_add]

private lemma gatedForm_smul_left {o m d : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ) (c : ℝ)
    (D : Matrix (Fin o) (Fin m) ℝ) (U : Matrix (Fin m) (Fin d) ℝ) :
    gatedForm g x (c • D) U = c • gatedForm g x D U := by exact smul_mulVec c D _

private lemma gated_smul {m d : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ) (c : ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) :
    (fun i => g i * ((c • U) *ᵥ x) i) = c • fun i => g i * (U *ᵥ x) i := by
      ext i
      simp only [mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      have key : Finset.sum Finset.univ (fun (i_1 : Fin d) => (g i * (c * U i i_1 * x i_1) : ℝ)) = Finset.sum Finset.univ fun (i_1 : Fin d) => (c * (g i * (U i i_1 * x i_1)) : ℝ) := Finset.sum_congr rfl (by rintro i_1 h_in; show g i * (c * U i i_1 * x i_1) = c * (g i * (U i i_1 * x i_1)); ring1)
      exact key

private lemma gatedForm_smul_right {o m d : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ) (c : ℝ)
    (D : Matrix (Fin o) (Fin m) ℝ) (U : Matrix (Fin m) (Fin d) ℝ) :
    gatedForm g x D (c • U) = c • gatedForm g x D U := by simp only [gatedForm, gated_smul, mulVec_smul]

private lemma hom_sum {A B : Type*} [AddCommGroup A] [AddCommGroup B] (F : A →+ B) {M : ℕ} (v : Fin M → A) :
    F (∑ r, v r) = ∑ r, F (v r) := by exact map_sum F v _

private lemma mk_hom_sum {A B : Type*} [AddCommGroup A] [AddCommGroup B] (F : A → B)
    (hadd : ∀ a b, F (a + b) = F a + F b) {M : ℕ} (v : Fin M → A) :
    AddMonoidHom.mk' F hadd (∑ r, v r) = ∑ r, AddMonoidHom.mk' F hadd (v r) := by exact hom_sum _ v

private lemma map_finset_sum_of_add {A B : Type*} [AddCommGroup A] [AddCommGroup B] (F : A → B)
    (hadd : ∀ a b, F (a + b) = F a + F b) {M : ℕ} (v : Fin M → A) :
    F (∑ r, v r) = ∑ r, F (v r) := by exact mk_hom_sum F hadd v

private lemma sum_mulVec_fin {o m M : ℕ} (D : Fin M → Matrix (Fin o) (Fin m) ℝ) (v : Fin m → ℝ) :
    (∑ r, D r) *ᵥ v = ∑ r, D r *ᵥ v := by exact sum_mulVec _ D v

private lemma gatedForm_sum_left {o m d M : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (D : Fin M → Matrix (Fin o) (Fin m) ℝ) (U : Matrix (Fin m) (Fin d) ℝ) :
    gatedForm g x (∑ r, D r) U = ∑ r, gatedForm g x (D r) U := by exact sum_mulVec_fin D _

private lemma gatedForm_sum_right {o m d M : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (D : Matrix (Fin o) (Fin m) ℝ) (U : Fin M → Matrix (Fin m) (Fin d) ℝ) :
    gatedForm g x D (∑ r, U r) = ∑ r, gatedForm g x D (U r) := by exact map_finset_sum_of_add _ (gatedForm_add_right g x D) U

private lemma gatedForm_comb_left {o m d M : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ) (w : Fin M → ℝ)
    (D : Fin M → Matrix (Fin o) (Fin m) ℝ) (U : Matrix (Fin m) (Fin d) ℝ) :
    gatedForm g x (∑ r, w r • D r) U = ∑ r, w r • gatedForm g x (D r) U := by
      rw [PlatonicRep.ThetaWeightSpace.gatedForm_sum_left]
      simp only [Eq.trans, PlatonicRep.ThetaWeightSpace.gatedForm_smul_left]

private lemma gatedForm_comb_right {o m d M : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ) (w : Fin M → ℝ)
    (D : Matrix (Fin o) (Fin m) ℝ) (U : Fin M → Matrix (Fin m) (Fin d) ℝ) :
    gatedForm g x D (∑ r, w r • U r) = ∑ r, w r • gatedForm g x D (U r) := by
      rw [PlatonicRep.ThetaWeightSpace.gatedForm_sum_right]
      simp only [Eq.trans, PlatonicRep.ThetaWeightSpace.gatedForm_smul_right]

private lemma vec_rearrange {o : ℕ} (p q r s : Fin o → ℝ) : p + q + (r + s) = p + r + q + s := by
  funext x
  simp
  ring

private lemma gatedForm_expand {o m d : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (D D' : Matrix (Fin o) (Fin m) ℝ) (U U' : Matrix (Fin m) (Fin d) ℝ) :
    gatedForm g x (D + D') (U + U') =
      gatedForm g x D U + gatedForm g x D' U + gatedForm g x D U' + gatedForm g x D' U' := by
        rw [gatedForm_add_left]
        simp only [gatedForm_add_right, vec_rearrange]

private lemma weighted_sum_const {o M : ℕ} (w : Fin M → ℝ) (hw : ∑ r, w r = 1) (v : Fin o → ℝ) :
    ∑ r, w r • v = v := by
      rw [← Finset.sum_smul]
      aesop (add safe Finset.sum_smul)

private lemma smul_add_four {o : ℕ} (c : ℝ) (b p q s : Fin o → ℝ) :
    c • (b + p + q + s) = c • b + c • p + c • q + c • s := by
      funext x
      simp
      ring

private lemma sum_add_four {o M : ℕ} (b p q s : Fin M → Fin o → ℝ) :
    ∑ r, (b r + p r + q r + s r) = ∑ r, b r + ∑ r, p r + ∑ r, q r + ∑ r, s r := by
      have key : ∑ r : Fin M, (b r + (p r + (q r + (s r + -1 * (b r + p r + q r + s r))))) = (0 : Fin o → ℝ) := Finset.sum_eq_zero fun r _ => by ring
      have key_sum : ∑ r : Fin M, (b r + (p r + (q r + (s r + -1 * (b r + p r + q r + s r))))) = ∑ r : Fin M, b r + (∑ r : Fin M, p r + (∑ r : Fin M, q r + (∑ r : Fin M, s r + -1 * ∑ r : Fin M, (b r + p r + q r + s r)))) := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.mul_sum _ _ _).symm)))))))
      linear_combination key_sum - key

private lemma weighted_sum_four_step {o M : ℕ} (w : Fin M → ℝ) (b : Fin o → ℝ)
    (p q s : Fin M → Fin o → ℝ) :
    ∑ r, w r • (b + p r + q r + s r) =
      ∑ r, w r • b + ∑ r, w r • p r + ∑ r, w r • q r + ∑ r, w r • s r := by simp only [smul_add_four, sum_add_four]

private lemma weighted_sum_four {o M : ℕ} (w : Fin M → ℝ) (hw : ∑ r, w r = 1) (b : Fin o → ℝ)
    (p q s : Fin M → Fin o → ℝ) :
    ∑ r, w r • (b + p r + q r + s r) =
      b + ∑ r, w r • p r + ∑ r, w r • q r + ∑ r, w r • s r := by
        rw [weighted_sum_four_step]
        aesop (add safe weighted_sum_const)

/-- Interaction remainder of several adapters `(ΔD r, ΔU r)` with weights `w r`: the bilinear term
of the merged adapter minus the weighted bilinear terms of the single adapters. -/
def adapterCross {o m d M : ℕ} (act : ℝ → ℝ) (Wgate : Matrix (Fin m) (Fin d) ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (ΔD : Fin M → Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) (x : Fin d → ℝ) : Fin o → ℝ :=
  (∑ r, w r • ΔD r) *ᵥ (fun i => act ((Wgate *ᵥ x) i) * ((∑ r, w r • ΔU r) *ᵥ x) i) -
    ∑ r, w r • (ΔD r *ᵥ fun i => act ((Wgate *ᵥ x) i) * (ΔU r *ᵥ x) i)

private lemma adapterCross_eq_form {o m d M : ℕ} (act : ℝ → ℝ) (Wgate : Matrix (Fin m) (Fin d) ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (ΔD : Fin M → Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) (x : Fin d → ℝ) :
    adapterCross act Wgate ΔU ΔD w x =
      gatedForm (gateValues act Wgate x) x (∑ r, w r • ΔD r) (∑ r, w r • ΔU r) -
        ∑ r, w r • gatedForm (gateValues act Wgate x) x (ΔD r) (ΔU r) := by simp only [adapterCross, gatedForm, gateValues]

private lemma ensemble_expand {o m d M : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (D : Matrix (Fin o) (Fin m) ℝ) (U : Matrix (Fin m) (Fin d) ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (ΔD : Fin M → Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) :
    ∑ r, w r • gatedForm g x (D + ΔD r) (U + ΔU r) =
      ∑ r, w r • (gatedForm g x D U + gatedForm g x (ΔD r) U + gatedForm g x D (ΔU r) +
        gatedForm g x (ΔD r) (ΔU r)) := by simp [PlatonicRep.ThetaWeightSpace.gatedForm_expand]

private lemma ensemble_form {o m d M : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (D : Matrix (Fin o) (Fin m) ℝ) (U : Matrix (Fin m) (Fin d) ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (ΔD : Fin M → Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) (hw : ∑ r, w r = 1) :
    ∑ r, w r • gatedForm g x (D + ΔD r) (U + ΔU r) =
      gatedForm g x D U + ∑ r, w r • gatedForm g x (ΔD r) U + ∑ r, w r • gatedForm g x D (ΔU r) +
        ∑ r, w r • gatedForm g x (ΔD r) (ΔU r) := by
          rw [ensemble_expand]
          apply weighted_sum_four; assumption

private lemma four_glue {o : ℕ} {X a p q s p' q' : Fin o → ℝ} (h : X = a + p + q + s) (hp : p = p')
    (hq : q = q') : X = a + p' + q' + s := by exact Eq.trans (Eq.trans h (congrArg (fun x => x + s) (congrArg (fun x => x + q) (congrArg (fun x => a + x) hp)))) (congrArg (fun x => x + s) (congrArg (fun x => a + p' + x) hq))

private lemma merged_form {o m d M : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (D : Matrix (Fin o) (Fin m) ℝ) (U : Matrix (Fin m) (Fin d) ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (ΔD : Fin M → Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) :
    gatedForm g x (D + ∑ r, w r • ΔD r) (U + ∑ r, w r • ΔU r) =
      gatedForm g x D U + ∑ r, w r • gatedForm g x (ΔD r) U + ∑ r, w r • gatedForm g x D (ΔU r) +
        gatedForm g x (∑ r, w r • ΔD r) (∑ r, w r • ΔU r) := by exact four_glue (gatedForm_expand g x D _ U _) (gatedForm_comb_left g x w ΔD U) (gatedForm_comb_right g x w D ΔU)

private lemma sub_glue_eq {o : ℕ} (X Y b c e : Fin o → ℝ) (hX : X = b + c) (hY : Y = b + e) :
    X = Y + (c - e) := by exact Eq.trans (Eq.trans hX (show b + c = b + e + (c - e) from by abel)) (congrArg (fun x => x + (c - e)) (Eq.symm hY))

private lemma merged_eq_ensemble {o m d M : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (D : Matrix (Fin o) (Fin m) ℝ) (U : Matrix (Fin m) (Fin d) ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (ΔD : Fin M → Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) (hw : ∑ r, w r = 1) :
    gatedForm g x (D + ∑ r, w r • ΔD r) (U + ∑ r, w r • ΔU r) =
      ∑ r, w r • gatedForm g x (D + ΔD r) (U + ΔU r) +
        (gatedForm g x (∑ r, w r • ΔD r) (∑ r, w r • ΔU r) -
          ∑ r, w r • gatedForm g x (ΔD r) (ΔU r)) := by exact sub_glue_eq _ _ _ _ _ (merged_form g x D U ΔU ΔD w) (ensemble_form g x D U ΔU ΔD w hw)

/-- **Several adapters on one frozen base.** All adapters change the up and down weights of the
same block and leave its gate alone, so there is no permutation or scaling to align. For weights
with sum `1`, the block with the weighted sum of the adapters equals the weighted ensemble of the
adapted blocks plus the explicit bilinear remainder `adapterCross`. -/
theorem swiglu_shared_base_multi_adapter_decomp {o m d M : ℕ} (act : ℝ → ℝ)
    (Wgate Wup : Matrix (Fin m) (Fin d) ℝ) (Wdown : Matrix (Fin o) (Fin m) ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (ΔD : Fin M → Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) (hw : ∑ r, w r = 1) (x : Fin d → ℝ) :
    swigluEval act Wgate (Wup + ∑ r, w r • ΔU r) (Wdown + ∑ r, w r • ΔD r) x =
      ∑ r, w r • swigluEval act Wgate (Wup + ΔU r) (Wdown + ΔD r) x +
        adapterCross act Wgate ΔU ΔD w x := by exact merged_eq_ensemble _ x Wdown Wup ΔU ΔD w hw

/-- Frobenius norm of a real matrix. -/
noncomputable def frobNorm {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : ℝ := √(∑ i, ∑ j, A i j ^ 2)

private lemma l2norm_eq_sqrt_sum {a : ℕ} (v : Fin a → ℝ) : l2norm v = √(∑ i, v i ^ 2) := by simp only [l2norm, dotProduct, pow_two]

private lemma mulVec_entry_sum {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) (i : Fin a) :
    (A *ᵥ v) i = ∑ j, A i j * v j := by rfl

private lemma mulVec_entry_sq_le {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ)
    (i : Fin a) : (A *ᵥ v) i ^ 2 ≤ (∑ j, A i j ^ 2) * ∑ j, v j ^ 2 := by simp only [mulVec_entry_sum, Finset.sum_mul_sq_le_sq_mul_sq]

private lemma sum_le_sum_fin {a : ℕ} (u v : Fin a → ℝ) (h : ∀ i, u i ≤ v i) :
    ∑ i, u i ≤ ∑ i, v i := by exact Finset.sum_le_sum fun i a1 => h i

private lemma sum_le_sum_mul {a : ℕ} (u r : Fin a → ℝ) (s : ℝ) (h : ∀ i, u i ≤ r i * s) :
    ∑ i, u i ≤ (∑ i, r i) * s := by
      have key : (0 : ℝ) ≤ ∑ i : Fin a, (s * r i + -1 * u i) := Finset.sum_nonneg fun i _ => by have p := h i; linarith
      have key_sum : ∑ i : Fin a, (s * r i + -1 * u i) = s * ∑ i : Fin a, r i + -1 * ∑ i : Fin a, u i := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)
      linear_combination key + key_sum

private lemma mulVec_sum_sq_le {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    ∑ i, (A *ᵥ v) i ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * ∑ j, v j ^ 2 := by exact sum_le_sum_mul _ _ _ (mulVec_entry_sq_le A v)

private lemma sum_sq_nonneg' {a : ℕ} (v : Fin a → ℝ) : 0 ≤ ∑ i, v i ^ 2 := by exact Finset.sum_nonneg fun i a1 => sq_nonneg _

private lemma sum_sum_sq_nonneg {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    0 ≤ ∑ i, ∑ j, A i j ^ 2 := by exact Finset.sum_nonneg fun i a1 => sum_sq_nonneg' _

private lemma sqrt_le_mul_sqrt (s a b : ℝ) (ha : 0 ≤ a) (h : s ≤ a * b) : √s ≤ √a * √b := by linarith [Real.sqrt_mul ha b, Real.sqrt_le_sqrt h]

private lemma sqrt_mulVec_le {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    √(∑ i, (A *ᵥ v) i ^ 2) ≤ √(∑ i, ∑ j, A i j ^ 2) * √(∑ j, v j ^ 2) := by exact sqrt_le_mul_sqrt _ _ _ (sum_sum_sq_nonneg A) (mulVec_sum_sq_le A v)

private lemma l2norm_mulVec_le {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    l2norm (A *ᵥ v) ≤ frobNorm A * l2norm v := by simp only [l2norm_eq_sqrt_sum, frobNorm, sqrt_mulVec_le]

private lemma gated_entry_sq_le (g u G : ℝ) (hg : |g| ≤ G) : (g * u) ^ 2 ≤ G ^ 2 * u ^ 2 := by
  have h_mul0 : (0 : ℝ) ≤ (G + g) * (G - g) * u ^ 2 := by linear_combination mul_nonneg (sub_nonneg.2 (abs_le.1 hg).1) (mul_nonneg (sub_nonneg.2 (abs_le.1 hg).2) (sq_nonneg u))
  have h_id : G ^ 2 * u ^ 2 - (g * u) ^ 2 = (G + g) * (G - g) * u ^ 2 := by ring
  linarith only [h_mul0, h_id]

private lemma sum_le_mul_sum_fin {a : ℕ} (u r : Fin a → ℝ) (s : ℝ) (h : ∀ i, u i ≤ s * r i) :
    ∑ i, u i ≤ s * ∑ i, r i := by
      have key : (0 : ℝ) ≤ ∑ i : Fin a, (s * r i + -1 * u i) := Finset.sum_nonneg fun i _ => by have p := h i; linarith
      have key_sum : ∑ i : Fin a, (s * r i + -1 * u i) = s * ∑ i : Fin a, r i + -1 * ∑ i : Fin a, u i := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)
      linear_combination key + key_sum

private lemma gated_sum_sq_le {m : ℕ} (g u : Fin m → ℝ) (G : ℝ) (hg : ∀ i, |g i| ≤ G) :
    ∑ i, (g i * u i) ^ 2 ≤ G ^ 2 * ∑ i, u i ^ 2 := by exact sum_le_mul_sum_fin _ _ _ fun i => gated_entry_sq_le _ _ G (hg i)

private lemma sqrt_sq_mul (G s t : ℝ) (hG : 0 ≤ G) (h : t ≤ G ^ 2 * s) : √t ≤ G * √s := by
  rw [← Real.sqrt_sq hG, ← Real.sqrt_mul (sq_nonneg G)]
  apply Real.sqrt_le_sqrt
  exact h

private lemma sqrt_gated_le {m : ℕ} (g u : Fin m → ℝ) (G : ℝ) (hG : 0 ≤ G)
    (hg : ∀ i, |g i| ≤ G) : √(∑ i, (g i * u i) ^ 2) ≤ G * √(∑ i, u i ^ 2) := by exact sqrt_sq_mul G _ _ hG (gated_sum_sq_le g u G hg)

private lemma l2norm_gated_le {m : ℕ} (g u : Fin m → ℝ) (G : ℝ) (hG : 0 ≤ G)
    (hg : ∀ i, |g i| ≤ G) : l2norm (fun i => g i * u i) ≤ G * l2norm u := by
      rw [l2norm_eq_sqrt_sum]
      nlinarith [l2norm_eq_sqrt_sum u, sqrt_gated_le g u G hG hg]

private lemma frobNorm_nonneg {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ frobNorm A := by exact Real.sqrt_nonneg _

private lemma l2norm_nonneg' {a : ℕ} (v : Fin a → ℝ) : 0 ≤ l2norm v := by exact Real.sqrt_nonneg _

private lemma chain_first (p q r D G U X : ℝ) (h1 : p ≤ D * q) (h2 : q ≤ G * r) (h3 : r ≤ U * X)
    (hD : 0 ≤ D) (hG : 0 ≤ G) : p ≤ D * (G * (U * X)) := by
      have key0 : p ≤ D * q := le_of_eq_of_le (by ring1) (le_of_le_of_eq h1 (by ring1))
      have key1 : D * q ≤ D * G * r := le_of_eq_of_le (by ring1) (le_of_le_of_eq (mul_le_mul_of_nonneg_left h2 (show 0 ≤ D by positivity)) (by ring1))
      have key2 : D * G * r ≤ D * G * U * X := le_of_eq_of_le (by ring1) (le_of_le_of_eq (mul_le_mul_of_nonneg_left h3 (show 0 ≤ D * G by positivity)) (by ring1))
      have goal' : p ≤ D * G * U * X := by linarith only [key0, key1, key2]
      exact le_of_eq_of_le (by ring1) (le_of_le_of_eq goal' (by ring1))

private lemma product_mono (D U a b : ℝ) (hD : 0 ≤ D) (hU : 0 ≤ U) (hDb : D ≤ b) (hUa : U ≤ a) :
    D * U ≤ a * b := by
      have sign3 : 0 ≤ b := by linarith only [hDb, show (0 : ℝ) ≤ D by positivity]
      have sign2 : 0 ≤ a := by linarith only [hUa, show (0 : ℝ) ≤ U by positivity]
      have key0 : D * U ≤ U * b := le_of_eq_of_le (by ring1) (le_of_le_of_eq (mul_le_mul_of_nonneg_left hDb (show 0 ≤ U by positivity)) (by ring1))
      have key1 : U * b ≤ a * b := le_of_eq_of_le (by ring1) (le_of_le_of_eq (mul_le_mul_of_nonneg_left hUa (show 0 ≤ b by positivity)) (by ring1))
      have goal' : D * U ≤ a * b := by linarith only [key0, key1, show (0 : ℝ) ≤ D * U by positivity, show (0 : ℝ) ≤ a * b by positivity, show (0 : ℝ) ≤ U * b by positivity]
      exact le_of_eq_of_le (by ring1) (le_of_le_of_eq goal' (by ring1))

private lemma chain_second (D U G X a b : ℝ) (hG : 0 ≤ G) (hX : 0 ≤ X) (h : D * U ≤ a * b) :
    D * (G * (U * X)) ≤ G * a * b * X := by linarith only [h, mul_le_mul_of_nonneg_left h (show 0 ≤ G * X by positivity)]

private lemma gatedForm_bound_first {o m d : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (D : Matrix (Fin o) (Fin m) ℝ) (U : Matrix (Fin m) (Fin d) ℝ) (G : ℝ) (hG : 0 ≤ G)
    (hg : ∀ i, |g i| ≤ G) :
    l2norm (gatedForm g x D U) ≤ frobNorm D * (G * (frobNorm U * l2norm x)) := by exact chain_first _ _ _ _ G _ _ (l2norm_mulVec_le D _) (l2norm_gated_le g _ G hG hg) (l2norm_mulVec_le U x) (frobNorm_nonneg D) hG

private lemma gatedForm_bound_second {o m d : ℕ} (D : Matrix (Fin o) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) (G a b : ℝ) (hG : 0 ≤ G)
    (hU : frobNorm U ≤ a) (hD : frobNorm D ≤ b) :
    frobNorm D * (G * (frobNorm U * l2norm x)) ≤ G * a * b * l2norm x := by
      apply chain_second
      · linarith [frobNorm_nonneg U, l2norm_nonneg' x]
      · apply l2norm_nonneg'
      · exact product_mono (frobNorm D) (frobNorm U) a b (frobNorm_nonneg D) (frobNorm_nonneg U) hD hU

private lemma gatedForm_bound {o m d : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (D : Matrix (Fin o) (Fin m) ℝ) (U : Matrix (Fin m) (Fin d) ℝ) (G a b : ℝ) (hG : 0 ≤ G)
    (hg : ∀ i, |g i| ≤ G) (hU : frobNorm U ≤ a) (hD : frobNorm D ≤ b) :
    l2norm (gatedForm g x D U) ≤ G * a * b * l2norm x := by exact le_trans (gatedForm_bound_first g x D U G hG hg) (gatedForm_bound_second D U x G a b hG hU hD)

private lemma l2norm_smul_nonneg_le {o : ℕ} (c C : ℝ) (v : Fin o → ℝ) (hc : 0 ≤ c)
    (h : l2norm v ≤ C) : l2norm (c • v) ≤ c * C := by
      rw [l2norm_smul]
      have h_inst := abs_of_nonneg hc
      simp only [h_inst]
      exact mul_le_mul_of_nonneg_left ‹_› ‹_›

private lemma sum_weighted_const {M : ℕ} (w : Fin M → ℝ) (hw : ∑ r, w r = 1) (C : ℝ) :
    ∑ r, w r * C = C := by
      have key : ∑ r : Fin M, (-1 * (w r * C) + C * w r) = (0 : ℝ) := Finset.sum_eq_zero fun r _ => by ring
      have key_sum : ∑ r : Fin M, (-1 * (w r * C) + C * w r) = -1 * ∑ r : Fin M, w r * C + C * ∑ r : Fin M, w r := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)
      linear_combination key_sum - key + C * hw

private lemma convex_sum_step {o M : ℕ} (w : Fin M → ℝ) (hw0 : ∀ r, 0 ≤ w r)
    (v : Fin M → Fin o → ℝ) (C : ℝ) (h : ∀ r, l2norm (v r) ≤ C) :
    ∑ r, l2norm (w r • v r) ≤ ∑ r, w r * C := by exact sum_le_sum_fin _ _ fun i => l2norm_smul_nonneg_le _ C _ (hw0 i) (h i)

private lemma le_chain_three {p q r s : ℝ} (h1 : p ≤ q) (h2 : q ≤ r) (h3 : r = s) : p ≤ s := by exact by linarith

private lemma convex_sum_bound {o M : ℕ} (w : Fin M → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hw : ∑ r, w r = 1)
    (v : Fin M → Fin o → ℝ) (C : ℝ) (h : ∀ r, l2norm (v r) ≤ C) :
    l2norm (∑ r, w r • v r) ≤ C := by exact le_chain_three (l2norm_sum_le _) (convex_sum_step w hw0 v C h) (sum_weighted_const w hw C)

private lemma l2norm_le_of_eq {o : ℕ} {u v : Fin o → ℝ} {C : ℝ} (h : u = v) (hv : l2norm v ≤ C) :
    l2norm u ≤ C := by exact le_of_eq_of_le (congrArg (fun x => l2norm x) h) hv

private lemma weighted_right_bound {o m d M : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hw : ∑ r, w r = 1) (G a b : ℝ) (hG : 0 ≤ G)
    (hg : ∀ i, |g i| ≤ G) (hU : ∀ r, frobNorm (ΔU r) ≤ a) (hD : frobNorm D ≤ b) :
    l2norm (∑ r, w r • gatedForm g x D (ΔU r)) ≤ G * a * b * l2norm x := by exact convex_sum_bound w hw0 hw _ _ fun r => gatedForm_bound g x D _ G a b hG hg (hU r) hD

private lemma merged_inner_bound {o m d M : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hw : ∑ r, w r = 1) (G a b : ℝ) (hG : 0 ≤ G)
    (hg : ∀ i, |g i| ≤ G) (hU : ∀ r, frobNorm (ΔU r) ≤ a) (hD : frobNorm D ≤ b) :
    l2norm (gatedForm g x D (∑ r, w r • ΔU r)) ≤ G * a * b * l2norm x := by exact l2norm_le_of_eq (gatedForm_comb_right g x w D ΔU) (weighted_right_bound g x ΔU D w hw0 hw G a b hG hg hU hD)

private lemma weighted_left_bound {o m d M : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) (ΔD : Fin M → Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hw : ∑ r, w r = 1) (C : ℝ)
    (h : ∀ r, l2norm (gatedForm g x (ΔD r) U) ≤ C) :
    l2norm (gatedForm g x (∑ r, w r • ΔD r) U) ≤ C := by exact l2norm_le_of_eq (gatedForm_comb_left g x w ΔD U) (convex_sum_bound w hw0 hw _ C h)

private lemma merged_form_bound {o m d M : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (ΔD : Fin M → Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hw : ∑ r, w r = 1) (G a b : ℝ) (hG : 0 ≤ G)
    (hg : ∀ i, |g i| ≤ G) (hU : ∀ r, frobNorm (ΔU r) ≤ a) (hD : ∀ r, frobNorm (ΔD r) ≤ b) :
    l2norm (gatedForm g x (∑ r, w r • ΔD r) (∑ r, w r • ΔU r)) ≤ G * a * b * l2norm x := by exact weighted_left_bound g x _ ΔD w hw0 hw _ fun r => merged_inner_bound g x ΔU _ w hw0 hw G a b hG hg hU (hD r)

private lemma ensemble_form_bound {o m d M : ℕ} (g : Fin m → ℝ) (x : Fin d → ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (ΔD : Fin M → Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hw : ∑ r, w r = 1) (G a b : ℝ) (hG : 0 ≤ G)
    (hg : ∀ i, |g i| ≤ G) (hU : ∀ r, frobNorm (ΔU r) ≤ a) (hD : ∀ r, frobNorm (ΔD r) ≤ b) :
    l2norm (∑ r, w r • gatedForm g x (ΔD r) (ΔU r)) ≤ G * a * b * l2norm x := by exact convex_sum_bound w hw0 hw _ _ fun r => gatedForm_bound g x _ _ G a b hG hg (hU r) (hD r)

private lemma l2norm_sub_le_add {o : ℕ} (u v : Fin o → ℝ) : l2norm (u - v) ≤ l2norm u + l2norm v := by simp only [l2norm_eq_norm, WithLp.toLp_sub, norm_sub_le]

private lemma le_two_mul_of {a b c C : ℝ} (h : a ≤ b + c) (hb : b ≤ C) (hc : c ≤ C) : a ≤ 2 * C := by exact by linarith

private lemma l2norm_sub_le_two {o : ℕ} (u v : Fin o → ℝ) (C : ℝ) (hu : l2norm u ≤ C)
    (hv : l2norm v ≤ C) : l2norm (u - v) ≤ 2 * C := by exact le_two_mul_of (l2norm_sub_le_add u v) hu hv

private lemma l2norm_le_of_eq_sub {o : ℕ} (z u v : Fin o → ℝ) (C : ℝ) (hz : z = u - v)
    (hu : l2norm u ≤ C) (hv : l2norm v ≤ C) : l2norm z ≤ 2 * C := by exact l2norm_le_of_eq hz (l2norm_sub_le_two u v C hu hv)

private lemma adapterCross_bound {o m d M : ℕ} (act : ℝ → ℝ) (Wgate : Matrix (Fin m) (Fin d) ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (ΔD : Fin M → Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hw : ∑ r, w r = 1) (x : Fin d → ℝ) (G a b : ℝ)
    (hG : 0 ≤ G) (hg : ∀ i, |act ((Wgate *ᵥ x) i)| ≤ G) (hU : ∀ r, frobNorm (ΔU r) ≤ a)
    (hD : ∀ r, frobNorm (ΔD r) ≤ b) :
    l2norm (adapterCross act Wgate ΔU ΔD w x) ≤ 2 * (G * a * b * l2norm x) := by exact l2norm_le_of_eq_sub _ _ _ _ (adapterCross_eq_form act Wgate ΔU ΔD w x) (merged_form_bound _ x ΔU ΔD w hw0 hw G a b hG hg hU hD) (ensemble_form_bound _ x ΔU ΔD w hw0 hw G a b hG hg hU hD)

private lemma sub_eq_of_add_right {o : ℕ} {X Y c : Fin o → ℝ} (h : X = Y + c) : X - Y = c := by
  funext x
  simp [h]

private lemma multi_adapter_remainder_eq {o m d M : ℕ} (act : ℝ → ℝ)
    (Wgate Wup : Matrix (Fin m) (Fin d) ℝ) (Wdown : Matrix (Fin o) (Fin m) ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (ΔD : Fin M → Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) (hw : ∑ r, w r = 1) (x : Fin d → ℝ) :
    swigluEval act Wgate (Wup + ∑ r, w r • ΔU r) (Wdown + ∑ r, w r • ΔD r) x -
        ∑ r, w r • swigluEval act Wgate (Wup + ΔU r) (Wdown + ΔD r) x =
      adapterCross act Wgate ΔU ΔD w x := by exact sub_eq_of_add_right (swiglu_shared_base_multi_adapter_decomp act Wgate Wup Wdown ΔU ΔD w hw x)

/-- **Quadratic remainder bound.** For convex weights, gate values at most `G` in absolute value
at the input `x`, and adapters with Frobenius norms at most `a` (up) and `b` (down), the block with
merged adapters differs from the weighted ensemble by at most `2 G a b ‖x‖`. The bound is
of second order in the size of the adapters. -/
theorem swiglu_multi_adapter_remainder_le {o m d M : ℕ} (act : ℝ → ℝ)
    (Wgate Wup : Matrix (Fin m) (Fin d) ℝ) (Wdown : Matrix (Fin o) (Fin m) ℝ)
    (ΔU : Fin M → Matrix (Fin m) (Fin d) ℝ) (ΔD : Fin M → Matrix (Fin o) (Fin m) ℝ)
    (w : Fin M → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hw : ∑ r, w r = 1) (x : Fin d → ℝ) (G a b : ℝ)
    (hG : 0 ≤ G) (hg : ∀ i, |act ((Wgate *ᵥ x) i)| ≤ G) (hU : ∀ r, frobNorm (ΔU r) ≤ a)
    (hD : ∀ r, frobNorm (ΔD r) ≤ b) :
    l2norm (swigluEval act Wgate (Wup + ∑ r, w r • ΔU r) (Wdown + ∑ r, w r • ΔD r) x -
        ∑ r, w r • swigluEval act Wgate (Wup + ΔU r) (Wdown + ΔD r) x) ≤
      2 * (G * a * b * l2norm x) := by exact l2norm_le_of_eq (multi_adapter_remainder_eq act Wgate Wup Wdown ΔU ΔD w hw x) (adapterCross_bound act Wgate ΔU ΔD w hw0 hw x G a b hG hg hU hD)

end PlatonicRep.ThetaWeightSpace
