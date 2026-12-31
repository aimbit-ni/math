-- SPDX-License-Identifier: MIT
import PlatonicRep.Basic

/-!
# Multitask identifiability, whitening and the contrastive PMI kernel

Linear tasks with spanning task vectors determine a representation up to an invertible linear map,
and whitening on a common sample reduces that map to an orthogonal one. For the pairwise binary NCE
risk the optimal score is the log-odds score. The module derives the kernel of a pointwise optimal
encoder and an obstruction to its existence.
-/

open Matrix

namespace PlatonicRep.MultitaskPMI

export PlatonicRep (Rep repKernel IsOrthogonal featureMatrix)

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
    (v : Fin n → ℝ) : (M * N) *ᵥ v = M *ᵥ (N *ᵥ v) := by simp only [mulVec_mulVec]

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

private lemma eq_inv_mul_mulVec {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det)
    (v u : Fin d → ℝ) (h : M *ᵥ v = N *ᵥ u) : v = (M⁻¹ * N) *ᵥ u := by exact glue_trans2 v _ _ (eq_inv_mulVec M hM v _ h) (mulVec_assoc_join _ N u)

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

private lemma featureMatrix_linear {α : Type*} {n d : ℕ} (z f : Rep α d) (a : Fin n → α)
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : ∀ x, z x = B *ᵥ f x) :
    featureMatrix z a = featureMatrix f a * Bᵀ := by exact mat_ext _ _ (featureMatrix_entry z f a B hB)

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

private lemma rows_to_readout {α : Type*} {d m : ℕ} (z f : Rep α d) (U W : Matrix (Fin m) (Fin d) ℝ)
    (h : ∀ k x, W k ⬝ᵥ f x = U k ⬝ᵥ z x) : ∀ x, W *ᵥ f x = U *ᵥ z x := by
      (
        intro x
        exact mulVec_eq_of_rows W U _ _ fun k => h k x
      )

private lemma exists_readout_aux {α : Type*} {d m : ℕ} (z f : Rep α d) (U : Matrix (Fin m) (Fin d) ℝ)
    (h : ∃ W : Matrix (Fin m) (Fin d) ℝ, ∀ k x, W k ⬝ᵥ f x = U k ⬝ᵥ z x) :
    ∃ W : Matrix (Fin m) (Fin d) ℝ, ∀ x, W *ᵥ f x = U *ᵥ z x := by
      (
        obtain ⟨W, h1⟩ := h
        exact ⟨W, rows_to_readout z f U W h1⟩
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
    (1 + p / q) / (p / q) = (p + q) / p := by field_simp; ring

private lemma odds_ratio_right (p q : ℝ) (hq : 0 < q) : 1 + p / q = (p + q) / q := by field_simp; ring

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

private lemma log_congr (x y z : ℝ) (h : x = y) (h₂ : Real.log y = z) : Real.log x = z := by exact Eq.trans (congrArg (fun x => Real.log x) h) h₂

private lemma log_div_mul (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) :
    Real.log (r / (p * t)) = Real.log (r / p) - Real.log t := by exact log_congr _ _ _ (div_mul_split p r t) (log_div_of_pos _ t (by positivity) ht)

private lemma glue_mul_sub (p x y w : ℝ) (h : w = x - y) : p * x - p * y = p * w := by linear_combination -1 * p * h

private lemma gibbs_log (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) :
    p * Real.log (r / p) - p * Real.log t = p * Real.log (r / (p * t)) := by exact glue_mul_sub p _ _ _ (log_div_mul p r t hp hr ht)

private lemma gibbs_rhs (p r t : ℝ) (hp : 0 < p) (ht : 0 < t) :
    r / t - p = p * (r / (p * t) - 1) := by field_simp

private lemma mul_log_lt (p y : ℝ) (hp : 0 < p) (hy : 0 < y) (h1 : y ≠ 1) :
    p * Real.log y < p * (y - 1) := by exact mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hy h1) hp

private lemma gibbs_arg_pos (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) :
    0 < r / (p * t) := by exact by positivity

private lemma glue_sub_le (a b x y : ℝ) (h₁ : a = x) (h₂ : b = y) (h : x ≤ y) : a ≤ b := by exact le_of_le_of_eq (le_of_eq_of_le h₁ h) (Eq.symm h₂)

private lemma glue_sub_lt (a b x y : ℝ) (h₁ : a = x) (h₂ : b = y) (h : x < y) : a < b := by exact by linarith

private lemma gibbs_log_le (u t : ℝ) (hu : 0 < u) (ht : 0 < t) : Real.log u - Real.log t ≤ u / t - 1 := by
  have h_f6 : (0 : ℝ) ≤ u * t⁻¹ - Real.log u + Real.log t - 1 := by have h_t := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < u by linear_combination hu) (show (0 : ℝ) < t by linear_combination ht)); rw [Real.log_div (ne_of_gt (show (0 : ℝ) < u by linear_combination hu)) (ne_of_gt (show (0 : ℝ) < t by linear_combination ht))] at h_t; linear_combination h_t
  have h_mul0 : (0 : ℝ) ≤ u * t⁻¹ - Real.log u + Real.log t - 1 := by linear_combination h_f6
  have h_id : u / t - 1 - (Real.log u - Real.log t) = u * t⁻¹ - Real.log u + Real.log t - 1 := by ring
  linarith only [h_mul0, h_id]

private lemma gibbs_scale (p L v : ℝ) (hp : 0 < p) (h : L ≤ v) : p * L ≤ p * v := by exact mul_le_mul_of_nonneg_left h (by linarith)

private lemma gibbs_cancel (p r t : ℝ) (hp : 0 < p) : p * (r / p / t - 1) = r / t - p := by field_simp

private lemma gibbs_glue {p a b x y : ℝ} (h : p * (a - b) ≤ x) (hx : x = y) : p * a - p * b ≤ y := by exact by linarith

private lemma gibbs_log_ratio_le (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) :
    Real.log (r / p) - Real.log t ≤ r / p / t - 1 := by exact gibbs_log_le _ t (by positivity) ht

private lemma gibbs_scaled (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) :
    p * (Real.log (r / p) - Real.log t) ≤ p * (r / p / t - 1) := by exact gibbs_scale p _ _ hp (gibbs_log_ratio_le p r t hp hr ht)

private lemma gibbs_term (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) :
    p * Real.log (r / p) - p * Real.log t ≤ r / t - p := by exact gibbs_glue (gibbs_scaled p r t hp hr ht) (gibbs_cancel p r t hp)

private lemma gibbs_ne_one (p r t : ℝ) (hp : 0 < p) (ht : 0 < t) (hne : r ≠ p * t) :
    r / (p * t) ≠ 1 := by
      intro h0
      exact (sub_ne_zero.2 hne) (by linear_combination p * t * h0 - r * mul_inv_cancel₀ (show p ≠ 0 from (hp).ne') - r * p * p⁻¹ * mul_inv_cancel₀ (show t ≠ 0 from (ht).ne'))

private lemma gibbs_core_strict (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) (hne : r ≠ p * t) :
    p * Real.log (r / (p * t)) < p * (r / (p * t) - 1) := by exact mul_log_lt p _ hp (gibbs_arg_pos p r t hp hr ht) (gibbs_ne_one p r t hp ht hne)

private lemma gibbs_term_strict (p r t : ℝ) (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) (hne : r ≠ p * t) :
    p * Real.log (r / p) - p * Real.log t < r / t - p := by exact glue_sub_lt _ _ _ _ (gibbs_log p r t hp hr ht) (gibbs_rhs p r t hp ht) (gibbs_core_strict p r t hp hr ht hne)

private lemma gibbs_balance (p q e : ℝ) (he : 0 < e) :
    ((p + q) / ((1 + e) / e) - p) + ((p + q) / (1 + e) - q) = 0 := by field_simp; ring

private lemma one_add_exp_div_pos (s : ℝ) : 0 < (1 + Real.exp s) / Real.exp s := by exact by positivity

private lemma gibbs_first (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p * Real.log ((p + q) / p) - p * Real.log ((1 + Real.exp s) / Real.exp s) ≤
      (p + q) / ((1 + Real.exp s) / Real.exp s) - p := by exact gibbs_term p _ _ hp (by linarith) (by positivity)

private lemma gibbs_second (p q s : ℝ) (hp : 0 < p) (hq : 0 < q) :
    q * Real.log ((p + q) / q) - q * Real.log (1 + Real.exp s) ≤
      (p + q) / (1 + Real.exp s) - q := by exact gibbs_term q _ _ hq (by linarith) (by positivity)

private lemma gibbs_balance_exp (p q s : ℝ) :
    ((p + q) / ((1 + Real.exp s) / Real.exp s) - p) + ((p + q) / (1 + Real.exp s) - q) = 0 := by exact gibbs_balance p q _ (by positivity)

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
  simp [Real.log_exp]

private lemma odds_solve (p q e : ℝ) (hq : 0 < q) (he : 0 < e) (h : p + q = p * ((1 + e) / e)) :
    e = p / q := by linear_combination e * q⁻¹ * h - e * mul_inv_cancel₀ (show q ≠ 0 from (hq).ne') + (e * p * q⁻¹ + p * q⁻¹) * mul_inv_cancel₀ (show e ≠ 0 from (he).ne')

private lemma odds_ne_of_score (p q s : ℝ) (hq : 0 < q) (hs : s ≠ Real.log (p / q)) :
    p + q ≠ p * ((1 + Real.exp s) / Real.exp s) := by exact fun h => hs (eq_log_of_exp s _ (odds_solve p q _ hq (by positivity) h))

private lemma gibbs_strict_abs (p q T : ℝ) (hp : 0 < p) (hq : 0 < q) (hT : 0 < T) (hne : p + q ≠ p * T) :
    p * Real.log ((p + q) / p) - p * Real.log T < (p + q) / T - p := by exact gibbs_term_strict p _ T hp (by linarith) hT hne

private lemma glue_sum_lt (a b c e x y : ℝ) (h₁ : a - c < x) (h₂ : b - e ≤ y) (h₃ : x + y = 0) :
    a + b < c + e := by exact by linarith

private lemma gibbs_sum_abs (p q T S : ℝ) (hp : 0 < p) (hq : 0 < q) (hT : 0 < T) (hne : p + q ≠ p * T)
    (h₂ : q * Real.log ((p + q) / q) - q * Real.log S ≤ (p + q) / S - q)
    (h₃ : ((p + q) / T - p) + ((p + q) / S - q) = 0) :
    p * Real.log ((p + q) / p) + q * Real.log ((p + q) / q) < p * Real.log T + q * Real.log S := by exact glue_sum_lt _ _ _ _ _ _ (gibbs_strict_abs p q T hp hq hT hne) h₂ h₃

private lemma nce_strict_of_sum (p q s : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : p * Real.log ((p + q) / p) + q * Real.log ((p + q) / q) <
      p * Real.log ((1 + Real.exp s) / Real.exp s) + q * Real.log (1 + Real.exp s)) :
    ncePairLoss p q (Real.log (p / q)) < ncePairLoss p q s := by exact glue_sub_lt _ _ _ _ (ncePairLoss_opt p q hp hq) (ncePairLoss_eq p q s) h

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

/-- PMI score `log (P(z,z') / (k P(z) P(z')))` with `k` negatives per positive. If `k` or a marginal is
zero, the quotient and the score are `0` by the convention for division by zero. The theorems about
optimal kernels assume positive values. -/
noncomputable def pmiScore {Z : Type*} (k : ℝ) (Ppos : Z → Z → ℝ) (Pmarg : Z → ℝ) (z z' : Z) : ℝ :=
  Real.log (Ppos z z' / (k * Pmarg z * Pmarg z'))

private lemma ncePairLoss_zero_left (q s : ℝ) :
    ncePairLoss 0 q s = q * Real.log (1 + Real.exp s) := by
      (
        unfold ncePairLoss
        ring
      )

private lemma log_one_add_exp_lt (s : ℝ) :
    Real.log (1 + Real.exp (s - 1)) < Real.log (1 + Real.exp s) := by gcongr; linarith

private lemma ncePairLoss_zero_lt (q s : ℝ) (hq : 0 < q) :
    ncePairLoss 0 q (s - 1) < ncePairLoss 0 q s := by
      simp only [ncePairLoss_zero_left]
      nlinarith [ncePairLoss_zero_left s s, log_one_add_exp_lt s, mul_lt_mul_of_pos_left hq hq]

/-- With zero positive weight and positive negative weight the pair risk has no minimizer: every
score can be improved. The risk decreases to its infimum `0` as the score tends to `-∞`. -/
theorem ncePairLoss_zero_no_minimizer (q : ℝ) (hq : 0 < q) (s : ℝ) :
    ∃ t, ncePairLoss 0 q t < ncePairLoss 0 q s := by exact ⟨_, ncePairLoss_zero_lt q s hq⟩

/-- The encoder `f`, read through the observation map `ψ`, attains the minimal contrastive risk
at every pair of world states with positive co-occurrence. Pairs without co-occurrence are left
out, because their risk has no minimizer (`ncePairLoss_zero_no_minimizer`). -/
def PairOptimal {Z X : Type*} {d : ℕ} (k : ℝ) (Ppos : Z → Z → ℝ) (Pmarg : Z → ℝ) (ψ : Z → X)
    (f : Rep X d) : Prop :=
  ∀ z z', 0 < Ppos z z' → ∀ s,
    ncePairLoss (Ppos z z') (k * Pmarg z * Pmarg z') (repKernel f (ψ z) (ψ z')) ≤
      ncePairLoss (Ppos z z') (k * Pmarg z * Pmarg z') s

private lemma loss_eq_of_optimal (p q s : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : ∀ t, ncePairLoss p q s ≤ ncePairLoss p q t) :
    ncePairLoss p q s = ncePairLoss p q (Real.log (p / q)) := by exact le_antisymm (h _) (ncePairLoss_min p q hp hq s)

private lemma score_eq_of_optimal (p q s : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : ∀ t, ncePairLoss p q s ≤ ncePairLoss p q t) : s = Real.log (p / q) := by exact eq_of_strict _ _ s _ (loss_eq_of_optimal p q s hp hq h) (ncePairLoss_strict p q hp hq s)

/-- A pointwise optimal encoder has the PMI kernel at every pair with positive co-occurrence and
positive marginals. Other pairs may have probability zero. -/
theorem pairOptimal_kernel_eq_pmi {Z X : Type*} {d : ℕ} (k : ℝ) (hk : 0 < k) (Ppos : Z → Z → ℝ)
    (Pmarg : Z → ℝ) (ψ : Z → X) (f : Rep X d) (hf : PairOptimal k Ppos Pmarg ψ f) (z z' : Z)
    (hpos : 0 < Ppos z z') (hz : 0 < Pmarg z) (hz' : 0 < Pmarg z') :
    repKernel f (ψ z) (ψ z') = pmiScore k Ppos Pmarg z z' := by exact score_eq_of_optimal _ _ _ hpos (by positivity) (hf z z' hpos)

/-! ### Observable laws of a modality -/

/-- Pushforward of the positive-pair law along the observation map `ψ`: the probability that a
positive pair is observed as `(x, x')`. -/
def pushPos {Z X : Type*} [Fintype Z] [DecidableEq X] (ψ : Z → X) (Ppos : Z → Z → ℝ) (x x' : X) :
    ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z => ψ z = x), ∑ z' ∈ Finset.univ.filter (fun z' => ψ z' = x'),
    Ppos z z'

/-- Pushforward of the marginal law along the observation map `ψ`. -/
def pushMarg {Z X : Type*} [Fintype Z] [DecidableEq X] (ψ : Z → X) (Pmarg : Z → ℝ) (x : X) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z => ψ z = x), Pmarg z

/-- The encoder `f` of one modality attains the minimal contrastive risk of the observable law at
every pair of observations with positive co-occurrence. The encoder sees only `X`, so the weights
are the pushforward weights and not the weights of single world states. As in `PairOptimal`, pairs
without co-occurrence are left out, because their risk has no minimizer. -/
def ModalOptimal {Z X : Type*} [Fintype Z] [DecidableEq X] {d : ℕ} (k : ℝ) (Ppos : Z → Z → ℝ)
    (Pmarg : Z → ℝ) (ψ : Z → X) (f : Rep X d) : Prop :=
  ∀ x x', 0 < pushPos ψ Ppos x x' → ∀ s,
    ncePairLoss (pushPos ψ Ppos x x') (k * pushMarg ψ Pmarg x * pushMarg ψ Pmarg x')
        (repKernel f x x') ≤
      ncePairLoss (pushPos ψ Ppos x x') (k * pushMarg ψ Pmarg x * pushMarg ψ Pmarg x') s

/-- **Modality PMI.** An optimal encoder of a modality has the PMI kernel of the observable law.
The observation map `ψ` need not be injective. -/
theorem modalOptimal_kernel_eq_modal_pmi {Z X : Type*} [Fintype Z] [DecidableEq X] {d : ℕ} (k : ℝ)
    (hk : 0 < k) (Ppos : Z → Z → ℝ) (Pmarg : Z → ℝ) (ψ : Z → X) (f : Rep X d)
    (hf : ModalOptimal k Ppos Pmarg ψ f) (x x' : X) (hpos : 0 < pushPos ψ Ppos x x')
    (hx : 0 < pushMarg ψ Pmarg x) (hx' : 0 < pushMarg ψ Pmarg x') :
    repKernel f x x' = pmiScore k (pushPos ψ Ppos) (pushMarg ψ Pmarg) x x' := by exact score_eq_of_optimal _ _ _ hpos (by positivity) (hf x x' hpos)

private lemma mem_filter_equiv {Z X : Type*} [Fintype Z] [DecidableEq X] (ψ : Z ≃ X) (z w : Z) :
    w ∈ Finset.univ.filter (fun w => ψ w = ψ z) ↔ w = z := by simp [Finset.mem_filter]

private lemma eq_singleton_of_forall_mem {Z : Type*} (A : Finset Z) (z : Z) (h : ∀ w, w ∈ A ↔ w = z) : A = {z} := by aesop (add safe Finset.ext)

private lemma filter_equiv_eq {Z X : Type*} [Fintype Z] [DecidableEq X] (ψ : Z ≃ X) (z : Z) :
    Finset.univ.filter (fun w => ψ w = ψ z) = {z} := by exact eq_singleton_of_forall_mem _ z (mem_filter_equiv ψ z)

/-- A bijective observation map preserves the positive-pair law. -/
theorem pushPos_equiv {Z X : Type*} [Fintype Z] [DecidableEq X] (ψ : Z ≃ X) (Ppos : Z → Z → ℝ)
    (z z' : Z) : pushPos ψ Ppos (ψ z) (ψ z') = Ppos z z' := by simp only [pushPos, filter_equiv_eq, Finset.sum_singleton]

/-- A bijective observation map preserves the marginal law. -/
theorem pushMarg_equiv {Z X : Type*} [Fintype Z] [DecidableEq X] (ψ : Z ≃ X) (Pmarg : Z → ℝ)
    (z : Z) : pushMarg ψ Pmarg (ψ z) = Pmarg z := by simp only [pushMarg, filter_equiv_eq, Finset.sum_singleton]

private lemma pmiScore_push_equiv {Z X : Type*} [Fintype Z] [DecidableEq X] (k : ℝ) (ψ : Z ≃ X)
    (Ppos : Z → Z → ℝ) (Pmarg : Z → ℝ) (z z' : Z) :
    pmiScore k (pushPos ψ Ppos) (pushMarg ψ Pmarg) (ψ z) (ψ z') = pmiScore k Ppos Pmarg z z' := by
  simp only [pmiScore, pushPos_equiv, pushMarg_equiv]

private lemma pushPos_equiv_pos {Z X : Type*} [Fintype Z] [DecidableEq X] (ψ : Z ≃ X)
    (Ppos : Z → Z → ℝ) (z z' : Z) (h : 0 < Ppos z z') : 0 < pushPos ψ Ppos (ψ z) (ψ z') := by
      (
        have h1 := pushPos_equiv ψ Ppos z z'
        linarith
      )

private lemma pushMarg_equiv_pos {Z X : Type*} [Fintype Z] [DecidableEq X] (ψ : Z ≃ X)
    (Pmarg : Z → ℝ) (z : Z) (h : 0 < Pmarg z) : 0 < pushMarg ψ Pmarg (ψ z) := by
      (
        have h1 := pushMarg_equiv ψ Pmarg z
        linarith
      )

private lemma modal_kernel_push {Z X : Type*} [Fintype Z] [DecidableEq X] {d : ℕ} (k : ℝ)
    (hk : 0 < k) (Ppos : Z → Z → ℝ) (Pmarg : Z → ℝ) (ψ : Z ≃ X) (f : Rep X d)
    (hf : ModalOptimal k Ppos Pmarg ψ f) (z z' : Z) (hpos : 0 < Ppos z z') (hz : 0 < Pmarg z)
    (hz' : 0 < Pmarg z') :
    repKernel f (ψ z) (ψ z') = pmiScore k (pushPos ψ Ppos) (pushMarg ψ Pmarg) (ψ z) (ψ z') := by
  exact modalOptimal_kernel_eq_modal_pmi k hk Ppos Pmarg _ f hf _ _ (pushPos_equiv_pos ψ Ppos z z' hpos) (pushMarg_equiv_pos ψ Pmarg z hz) (pushMarg_equiv_pos ψ Pmarg z' hz')

private lemma modal_kernel_equiv {Z X : Type*} [Fintype Z] [DecidableEq X] {d : ℕ} (k : ℝ)
    (hk : 0 < k) (Ppos : Z → Z → ℝ) (Pmarg : Z → ℝ) (ψ : Z ≃ X) (f : Rep X d)
    (hf : ModalOptimal k Ppos Pmarg ψ f) (z z' : Z) (hpos : 0 < Ppos z z') (hz : 0 < Pmarg z)
    (hz' : 0 < Pmarg z') :
    repKernel f (ψ z) (ψ z') = pmiScore k Ppos Pmarg z z' := by exact Eq.trans (modal_kernel_push k hk Ppos Pmarg ψ f hf z z' hpos hz hz') (pmiScore_push_equiv k ψ Ppos Pmarg z z')

/-- **Cross-modal PMI convergence.** Text and vision encoders that are optimal for the observable
laws of their own modality have the same kernel on world states, namely the PMI kernel, at every
pair with positive co-occurrence. Both observation maps are bijections, which is what identifies
the observable laws with the world law. Feature dimensions may differ. -/
theorem cross_modal_pmi_convergence {Z X Y : Type*} [Fintype Z] [DecidableEq X] [DecidableEq Y]
    {d e : ℕ} (k : ℝ) (hk : 0 < k) (Ppos : Z → Z → ℝ) (Pmarg : Z → ℝ) (ψtext : Z ≃ X)
    (ψvis : Z ≃ Y) (ftext : Rep X d) (fvis : Rep Y e)
    (htext : ModalOptimal k Ppos Pmarg ψtext ftext) (hvis : ModalOptimal k Ppos Pmarg ψvis fvis)
    (z z' : Z) (hpos : 0 < Ppos z z') (hz : 0 < Pmarg z) (hz' : 0 < Pmarg z') :
    repKernel ftext (ψtext z) (ψtext z') = pmiScore k Ppos Pmarg z z' ∧
      repKernel fvis (ψvis z) (ψvis z') = pmiScore k Ppos Pmarg z z' := by exact ⟨modal_kernel_equiv k hk Ppos Pmarg ψtext ftext htext z z' hpos hz hz', modal_kernel_equiv k hk Ppos Pmarg ψvis fvis hvis z z' hpos hz hz'⟩

private lemma repKernel_congr {X : Type*} {d : ℕ} (f : Rep X d) {x x' y y' : X} (h : x = y)
    (h' : x' = y') : repKernel f x x' = repKernel f y y' := by
      subst h
      subst h'
      exact Eq.refl (repKernel f x x')

private lemma eq_of_common {a b x y : ℝ} (hx : a = x) (hy : b = y) (h : a = b) : x = y := by exact by linarith

private lemma pair_scores_eq {Z X : Type*} {d : ℕ} (k : ℝ) (hk : 0 < k) (Ppos : Z → Z → ℝ)
    (Pmarg : Z → ℝ) (ψ : Z → X) (f : Rep X d) (hf : PairOptimal k Ppos Pmarg ψ f)
    (hpos : ∀ z z', 0 < Ppos z z') (hmarg : ∀ z, 0 < Pmarg z) (z z' w w' : Z) (h : ψ z = ψ w)
    (h' : ψ z' = ψ w') : pmiScore k Ppos Pmarg z z' = pmiScore k Ppos Pmarg w w' := by exact eq_of_common (pairOptimal_kernel_eq_pmi k hk Ppos Pmarg ψ f hf z z' (hpos z z') (hmarg z) (hmarg z')) (pairOptimal_kernel_eq_pmi k hk Ppos Pmarg ψ f hf w w' (hpos w w') (hmarg w) (hmarg w')) (repKernel_congr f h h')

/-- Joint law of two correlated binary world states: `3/8` on the diagonal, `1/8` off it. -/
noncomputable def coarseJoint (z z' : Fin 2) : ℝ := if z = z' then 3 / 8 else 1 / 8

/-- Uniform marginal law of the two world states. -/
noncomputable def coarseMarg (_z : Fin 2) : ℝ := 1 / 2

/-- An observation map that sends both world states to the same observation. -/
def coarseView (_z : Fin 2) : Fin 1 := 0

private lemma coarse_filter (x : Fin 1) :
    Finset.univ.filter (fun z : Fin 2 => coarseView z = x) = Finset.univ := by aesop (add safe coarseView)

private lemma coarse_pushPos_sum (x x' : Fin 1) :
    pushPos coarseView coarseJoint x x' = ∑ z, ∑ z', coarseJoint z z' := by simp only [pushPos, coarse_filter]

private lemma coarse_total : ∑ z, ∑ z', coarseJoint z z' = 1 := by
  simp only [coarseJoint]
  norm_num

private lemma coarse_pushPos (x x' : Fin 1) : pushPos coarseView coarseJoint x x' = 1 := by exact Eq.trans (coarse_pushPos_sum x x') coarse_total

private lemma coarse_pushMarg_sum (x : Fin 1) :
    pushMarg coarseView coarseMarg x = ∑ z, coarseMarg z := by simp only [pushMarg, coarse_filter]

private lemma coarse_marg_total : ∑ z, coarseMarg z = 1 := by simp [coarseMarg]

private lemma coarse_pushMarg (x : Fin 1) : pushMarg coarseView coarseMarg x = 1 := by exact Eq.trans (coarse_pushMarg_sum x) coarse_marg_total

private lemma coarse_kernel (x x' : Fin 1) :
    repKernel (fun _ : Fin 1 => (0 : Fin 1 → ℝ)) x x' = Real.log (1 / (1 * 1 * 1)) := by simp [repKernel]

private lemma coarse_loss (t : ℝ) :
    ncePairLoss 1 (1 * 1 * 1) (Real.log (1 / (1 * 1 * 1))) ≤ ncePairLoss 1 (1 * 1 * 1) t := by exact ncePairLoss_min _ _ (by linarith) (by linarith) t

private lemma coarse_modal_step (x x' : Fin 1) (s : ℝ) :
    ncePairLoss (pushPos coarseView coarseJoint x x')
        (1 * pushMarg coarseView coarseMarg x * pushMarg coarseView coarseMarg x')
        (repKernel (fun _ : Fin 1 => (0 : Fin 1 → ℝ)) x x') ≤
      ncePairLoss (pushPos coarseView coarseJoint x x')
        (1 * pushMarg coarseView coarseMarg x * pushMarg coarseView coarseMarg x') s := by simp only [coarse_pushPos, coarse_pushMarg, coarse_kernel, coarse_loss]

private lemma coarse_modalOptimal :
    ModalOptimal 1 coarseJoint coarseMarg coarseView (fun _ => (0 : Fin 1 → ℝ)) := by
      (
        unfold ModalOptimal
        exact fun x x' a => coarse_modal_step x x'
      )

private lemma coarse_score_diag : pmiScore 1 coarseJoint coarseMarg 0 0 = Real.log (3 / 2) := by
  simp only [pmiScore]
  rw [coarseJoint]
  rw [coarseMarg]
  norm_num

private lemma coarseJoint_off : coarseJoint 0 1 = 1 / 8 := by simp [coarseJoint]

private lemma off_ratio : (1 / 8 : ℝ) / (1 * (1 / 2) * (1 / 2)) = 1 / 2 := by exact by linarith

private lemma coarse_score_off : pmiScore 1 coarseJoint coarseMarg 0 1 = Real.log (1 / 2) := by
  simp only [pmiScore, coarseMarg, coarseJoint_off, off_ratio]

private lemma log_three_halves_pos : 0 < Real.log (3 / 2) := by exact by positivity

private lemma log_half_neg : Real.log (1 / 2) < 0 := by exact Real.log_neg (by linarith) (by linarith)

private lemma coarse_scores_ne :
    pmiScore 1 coarseJoint coarseMarg 0 0 ≠ pmiScore 1 coarseJoint coarseMarg 0 1 := by linarith [coarse_score_diag, coarse_score_off, log_three_halves_pos, log_half_neg]

private lemma coarseJoint_pos (z z' : Fin 2) : 0 < coarseJoint z z' := by
  (
    unfold coarseJoint
    positivity
  )

private lemma coarseMarg_pos (z : Fin 2) : 0 < coarseMarg z := by
  (
    unfold coarseMarg
    positivity
  )

private lemma coarseView_eq (z w : Fin 2) : coarseView z = coarseView w := by exact Subsingleton.elim _ _

private lemma coarse_scores_eq {d : ℕ} (f : Rep (Fin 1) d)
    (hf : PairOptimal 1 coarseJoint coarseMarg coarseView f) :
    pmiScore 1 coarseJoint coarseMarg 0 0 = pmiScore 1 coarseJoint coarseMarg 0 1 := by exact pair_scores_eq _ one_pos _ _ _ f hf coarseJoint_pos coarseMarg_pos _ _ _ _ rfl (coarseView_eq _ _)

private lemma coarse_not_pairOptimal {d : ℕ} (f : Rep (Fin 1) d) :
    ¬ PairOptimal 1 coarseJoint coarseMarg coarseView f := by exact fun h => PlatonicRep.MultitaskPMI.coarse_scores_ne (PlatonicRep.MultitaskPMI.coarse_scores_eq f h)

/-- **A non-injective modality.** Two correlated world states with one common observation. An
encoder that is optimal for the observable law exists, while no encoder of any dimension is optimal
at every pair of world states, because the two scores at `(0, 0)` and `(0, 1)` differ. -/
theorem modalOptimal_of_noninjective_view :
    ModalOptimal 1 coarseJoint coarseMarg coarseView (fun _ => (0 : Fin 1 → ℝ)) ∧
      ∀ (d : ℕ) (f : Rep (Fin 1) d), ¬ PairOptimal 1 coarseJoint coarseMarg coarseView f := by
        refine ⟨?_, ?_⟩
        · exact coarse_modalOptimal
        · intro d f h
          exact coarse_not_pairOptimal ‹_› ‹_›

private lemma sum_mul_self_nonneg' {d : ℕ} (v : Fin d → ℝ) : 0 ≤ ∑ i, v i * v i := by exact Finset.sum_nonneg fun i a => mul_self_nonneg _

private lemma repKernel_self_nonneg {α : Type*} {d : ℕ} (f : Rep α d) (x : α) :
    0 ≤ repKernel f x x := by exact sum_mul_self_nonneg' _

private lemma log_ratio_neg (a b : ℝ) (ha : 0 < a) (hab : a < b) : Real.log (a / b) < 0 := by
  have h_den3 : (0 : ℝ) < b := by (have h_mul0 : (0 : ℝ) < a := (by linear_combination ha); have h_mul1 : (0 : ℝ) < -a + b := (by linear_combination sub_pos.2 hab); have h_id : b - 0 = a + (-a + b) := (by ring); linarith only [h_mul0, h_mul1, h_id])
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

/-- **Realizability No-Go.** If some state of positive probability has negative self-PMI, no
encoder of any dimension is pointwise optimal, since a kernel is nonnegative on the diagonal. -/
theorem pairOptimal_unrealizable {Z X : Type*} {d : ℕ} (k : ℝ) (hk : 0 < k) (Ppos : Z → Z → ℝ)
    (Pmarg : Z → ℝ) (ψ : Z → X) (z : Z) (hpos : 0 < Ppos z z) (hmarg : 0 < Pmarg z)
    (hz : Ppos z z < k * Pmarg z * Pmarg z) (f : Rep X d) :
    ¬ PairOptimal k Ppos Pmarg ψ f := by exact fun h => absurd_of_kernel k Ppos Pmarg ψ z hpos hz f (pairOptimal_kernel_eq_pmi k hk Ppos Pmarg ψ f h z z hpos hmarg hmarg)

/-! ### Bad views: the additive nuisance term -/

/-- Positive-pair law of a modality with independent surface nuisance. -/
def productPos {Z H : Type*} (Pworld : Z → Z → ℝ) (Pnuis : H → H → ℝ) (a b : Z × H) : ℝ :=
  Pworld a.1 b.1 * Pnuis a.2 b.2

/-- Marginal law of a modality with independent surface nuisance. -/
def productMarg {Z H : Type*} (PZ : Z → ℝ) (PH : H → ℝ) (a : Z × H) : ℝ := PZ a.1 * PH a.2

private lemma quotient_split (k P Q a b c e : ℝ) :
    P * Q / (k * (a * c) * (b * e)) = P / (k * a * b) * (Q / (1 * c * e)) := by rw [div_mul_div_comm]; ring

private lemma log_mul_of_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log (a * b) = Real.log a + Real.log b := by rw [Real.log_mul] <;> positivity

private lemma log_prod_quot (k P Q a b c e : ℝ) (hk : 0 < k) (hP : 0 < P) (hQ : 0 < Q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    Real.log (P / (k * a * b) * (Q / (1 * c * e))) =
      Real.log (P / (k * a * b)) + Real.log (Q / (1 * c * e)) := by exact log_mul_of_pos _ _ (by positivity) (by positivity)

private lemma log_quotient_product (k P Q a b c e : ℝ) (hk : 0 < k) (hP : 0 < P) (hQ : 0 < Q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    Real.log (P * Q / (k * (a * c) * (b * e))) =
      Real.log (P / (k * a * b)) + Real.log (Q / (1 * c * e)) := by exact log_congr _ _ _ (quotient_split k P Q a b c e) (log_prod_quot k P Q a b c e hk hP hQ ha hb hc he)

/-- The PMI score of a product law is world PMI plus nuisance PMI, at every pair where the factors
are positive. -/
theorem pmiScore_product {Z H : Type*} (k : ℝ) (hk : 0 < k) (Pworld : Z → Z → ℝ)
    (Pnuis : H → H → ℝ) (PZ : Z → ℝ) (PH : H → ℝ) (a b : Z × H) (hw : 0 < Pworld a.1 b.1)
    (hn : 0 < Pnuis a.2 b.2) (hZa : 0 < PZ a.1) (hZb : 0 < PZ b.1) (hHa : 0 < PH a.2)
    (hHb : 0 < PH b.2) :
    pmiScore k (productPos Pworld Pnuis) (productMarg PZ PH) a b =
      pmiScore k Pworld PZ a.1 b.1 + pmiScore 1 Pnuis PH a.2 b.2 := by exact log_quotient_product k _ _ _ _ _ _ hk hw hn hZa hZb hHa hHb

private lemma log_zero_imp (x : ℝ) (hx : 0 < x) (h : Real.log x = 0) : x = 1 := by exact Real.eq_one_of_pos_of_log_eq_zero hx h

private lemma log_zero_rev (x : ℝ) (h : x = 1) : Real.log x = 0 := by exact log_congr x _ _ h Real.log_one

private lemma log_zero_iff_of_pos (x : ℝ) (hx : 0 < x) : Real.log x = 0 ↔ x = 1 := by
  constructor
  · apply log_zero_imp; assumption
  · intro h
    subst h
    simp only [log_zero_rev]

private lemma ratio_one_imp (P a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : P / (1 * a * b) = 1) : P = a * b := by linear_combination a * b * h - P * mul_inv_cancel₀ (show a ≠ 0 from (ha).ne') - P * a * a⁻¹ * mul_inv_cancel₀ (show b ≠ 0 from (hb).ne')

private lemma ratio_one_iff (P a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    P / (1 * a * b) = 1 ↔ P = a * b := by
      constructor
      · apply ratio_one_imp <;> assumption
      · intro h
        subst h
        field_simp

private lemma add_eq_self_iff (x a b : ℝ) (P : Prop) (h : x = a + b) (hb : b = 0 ↔ P) : x = a ↔ P := by
  constructor
  · grind (splits := 4) (ematch := 3)
  · simp_all

private lemma nuisance_pmi_ratio {H : Type*} (Pnuis : H → H → ℝ) (PH : H → ℝ) (η η' : H)
    (hn : 0 < Pnuis η η') (hη : 0 < PH η) (hη' : 0 < PH η') :
    pmiScore 1 Pnuis PH η η' = 0 ↔ Pnuis η η' / (1 * PH η * PH η') = 1 := by exact log_zero_iff_of_pos _ (by positivity)

private lemma nuisance_pmi_zero_iff {H : Type*} (Pnuis : H → H → ℝ) (PH : H → ℝ) (η η' : H)
    (hn : 0 < Pnuis η η') (hη : 0 < PH η) (hη' : 0 < PH η') :
    pmiScore 1 Pnuis PH η η' = 0 ↔ Pnuis η η' = PH η * PH η' := by exact Iff.trans (nuisance_pmi_ratio Pnuis PH η η' hn hη hη') (ratio_one_iff _ _ _ hη hη')

private lemma productPos_pos {Z H : Type*} (Pworld : Z → Z → ℝ) (Pnuis : H → H → ℝ) (a b : Z × H)
    (hw : 0 < Pworld a.1 b.1) (hn : 0 < Pnuis a.2 b.2) : 0 < productPos Pworld Pnuis a b := by exact mul_pos hw hn

private lemma productMarg_pos {Z H : Type*} (PZ : Z → ℝ) (PH : H → ℝ) (a : Z × H)
    (hZ : 0 < PZ a.1) (hH : 0 < PH a.2) : 0 < productMarg PZ PH a := by exact mul_pos hZ hH

private lemma bvk_id {Z : Type*} {d : ℕ} (k : ℝ) (hk : 0 < k) (Ppos : Z → Z → ℝ) (Pmarg : Z → ℝ)
    (f : Rep Z d) (hf : PairOptimal k Ppos Pmarg id f) (z z' : Z) (hpos : 0 < Ppos z z')
    (hz : 0 < Pmarg z) (hz' : 0 < Pmarg z') : repKernel f z z' = pmiScore k Ppos Pmarg z z' := by
  rw [← pairOptimal_kernel_eq_pmi]
  · assumption
  · assumption
  · assumption
  · assumption
  · assumption

private lemma product_kernel_eq {Z H : Type*} {d : ℕ} (k : ℝ) (hk : 0 < k) (Pworld : Z → Z → ℝ)
    (Pnuis : H → H → ℝ) (PZ : Z → ℝ) (PH : H → ℝ) (f : Rep (Z × H) d)
    (hf : PairOptimal k (productPos Pworld Pnuis) (productMarg PZ PH) id f) (a b : Z × H)
    (hw : 0 < Pworld a.1 b.1) (hn : 0 < Pnuis a.2 b.2) (hZa : 0 < PZ a.1) (hZb : 0 < PZ b.1)
    (hHa : 0 < PH a.2) (hHb : 0 < PH b.2) :
    repKernel f a b = pmiScore k (productPos Pworld Pnuis) (productMarg PZ PH) a b := by exact bvk_id k hk _ _ f hf a b (productPos_pos Pworld Pnuis a b hw hn) (productMarg_pos PZ PH a hZa hHa) (productMarg_pos PZ PH b hZb hHb)

private lemma product_score_sum {Z H : Type*} (k : ℝ) (hk : 0 < k) (Pworld : Z → Z → ℝ)
    (Pnuis : H → H → ℝ) (PZ : Z → ℝ) (PH : H → ℝ) (a b : Z × H) (x : ℝ)
    (hx : x = pmiScore k (productPos Pworld Pnuis) (productMarg PZ PH) a b)
    (hw : 0 < Pworld a.1 b.1) (hn : 0 < Pnuis a.2 b.2) (hZa : 0 < PZ a.1) (hZb : 0 < PZ b.1)
    (hHa : 0 < PH a.2) (hHb : 0 < PH b.2) :
    x = pmiScore k Pworld PZ a.1 b.1 + pmiScore 1 Pnuis PH a.2 b.2 := by
      (
        have h1 := pmiScore_product k hk Pworld Pnuis PZ PH a b hw hn hZa hZb hHa hHb
        linarith
      )

private lemma product_kernel_sum {Z H : Type*} {d : ℕ} (k : ℝ) (hk : 0 < k) (Pworld : Z → Z → ℝ)
    (Pnuis : H → H → ℝ) (PZ : Z → ℝ) (PH : H → ℝ) (f : Rep (Z × H) d)
    (hf : PairOptimal k (productPos Pworld Pnuis) (productMarg PZ PH) id f) (a b : Z × H)
    (hw : 0 < Pworld a.1 b.1) (hn : 0 < Pnuis a.2 b.2) (hZa : 0 < PZ a.1) (hZb : 0 < PZ b.1)
    (hHa : 0 < PH a.2) (hHb : 0 < PH b.2) :
    repKernel f a b = pmiScore k Pworld PZ a.1 b.1 + pmiScore 1 Pnuis PH a.2 b.2 := by exact product_score_sum k hk Pworld Pnuis PZ PH a b _ (product_kernel_eq k hk Pworld Pnuis PZ PH f hf a b hw hn hZa hZb hHa hHb) hw hn hZa hZb hHa hHb

/-- **Bad-view corruption.** At a pair where all factors are positive, an optimal encoder of the
nuisance-carrying modality has the world PMI kernel exactly when the nuisance is independent across
that pair. -/
theorem bad_view_kernel_eq_world_iff {Z H : Type*} {d : ℕ} (k : ℝ) (hk : 0 < k)
    (Pworld : Z → Z → ℝ) (Pnuis : H → H → ℝ) (PZ : Z → ℝ) (PH : H → ℝ) (f : Rep (Z × H) d)
    (hf : PairOptimal k (productPos Pworld Pnuis) (productMarg PZ PH) id f) (a b : Z × H)
    (hw : 0 < Pworld a.1 b.1) (hn : 0 < Pnuis a.2 b.2) (hZa : 0 < PZ a.1) (hZb : 0 < PZ b.1)
    (hHa : 0 < PH a.2) (hHb : 0 < PH b.2) :
    repKernel f a b = pmiScore k Pworld PZ a.1 b.1 ↔ Pnuis a.2 b.2 = PH a.2 * PH b.2 := by exact add_eq_self_iff _ _ _ _ (product_kernel_sum k hk Pworld Pnuis PZ PH f hf a b hw hn hZa hZb hHa hHb) (nuisance_pmi_zero_iff Pnuis PH _ _ hn hHa hHb)

/-! ### No-Go: too few tasks, or no whitening -/

private lemma nogo_wit_id (c : ℝ) : ∀ z : Fin 2 → ℝ, ![c, 0] ⬝ᵥ z = c * z 0 := by simp [dotProduct]

private lemma nogo_wit_proj (c : ℝ) : ∀ z : Fin 2 → ℝ, ![c, 0] ⬝ᵥ ![z 0, 0] = c * z 0 := by simp [dotProduct]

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

private lemma kernel_ne_of_values (f g : Rep (Fin 2 → ℝ) 2) (x : Fin 2 → ℝ) (hf : repKernel f x x = 1)
    (hg : repKernel g x x = 0) : repKernel f ≠ repKernel g := by aesop (add safe ne_of_values)

private lemma nogo_kernel_ne : repKernel (fun z : Fin 2 → ℝ => z) ≠
    repKernel (fun z : Fin 2 → ℝ => ![z 0, 0]) := by exact kernel_ne_of_values _ _ _ nogo_kernel_id nogo_kernel_proj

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

/-- **Task-rank disunion.** If all tasks read only the first world coordinate, two representations
solve every task exactly, have different kernels, and no invertible map relates them. -/
theorem task_rank_disunion_nogo :
    ∃ f g : Rep (Fin 2 → ℝ) 2,
      (∀ c : ℝ, Solves f (fun z => c * z 0) ∧ Solves g (fun z => c * z 0)) ∧
      repKernel f ≠ repKernel g ∧
      ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsUnit A.det ∧ ∀ z, g z = A *ᵥ f z := by exact ⟨_, _, fun c => ⟨(nogo_solves_both c).1, (nogo_solves_both c).2⟩, nogo_kernel_ne, nogo_no_map⟩

private lemma scale_det : IsUnit ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by simp

private lemma scale_mulVec (z : Fin 2 → ℝ) :
    (2 : ℝ) • z = ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ z := by simp only [one_mulVec, smul_mulVec]

private lemma scale_kernel :
    repKernel (fun z : Fin 2 → ℝ => (2 : ℝ) • z) ![0, 1] ![0, 1] = 4 := by
      simp only [repKernel]
      norm_num

private lemma one_ne_four : (1 : ℝ) ≠ 4 := by norm_num at *

private lemma scale_kernel_ne : repKernel (fun z : Fin 2 → ℝ => z) ≠
    repKernel (fun z : Fin 2 → ℝ => (2 : ℝ) • z) := by exact ne_of_values _ _ _ _ _ _ nogo_kernel_id scale_kernel one_ne_four

/-- **Whitening is necessary.** An invertible linear relation alone does not give equal kernels. -/
theorem linear_equivalence_without_whitening_nogo :
    ∃ (f g : Rep (Fin 2 → ℝ) 2) (A : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit A.det ∧ (∀ z, g z = A *ᵥ f z) ∧ repKernel f ≠ repKernel g := by exact ⟨_, _, _, scale_det, scale_mulVec, scale_kernel_ne⟩

end PlatonicRep.MultitaskPMI
