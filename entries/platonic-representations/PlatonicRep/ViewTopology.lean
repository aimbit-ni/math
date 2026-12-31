-- SPDX-License-Identifier: MIT
import PlatonicRep.Basic

/-!
# Mutual-kNN neighborhoods versus global metric scale

Neighborhoods defined by distance comparisons are invariant under strictly monotone distance warps.
Two configurations on a line agree on every distance comparison, although no similarity maps one to
the other and their linear CKA is below `1`.
-/

open Matrix

namespace PlatonicRep.ViewTopology

export PlatonicRep (Rep repDistSq gramMatrix centerMatrix frobInner cka gramMatrixFin)

/-- Mutual-kNN overlap of two neighbor sets. For `k = 0` it is `0` by the convention for division by
zero, and the theorems about full overlap assume `0 < k`. -/
noncomputable def mutualKnn {α : Type*} [DecidableEq α] (k : ℕ) (Nf Ng : Finset α) : ℝ :=
  ((Nf ∩ Ng).card : ℝ) / (k : ℝ)

/-- The overlap is symmetric in the two neighbor sets. -/
theorem mutualKnn_comm {α : Type*} [DecidableEq α] (k : ℕ) (Nf Ng : Finset α) :
    mutualKnn k Nf Ng = mutualKnn k Ng Nf := by simp only [mutualKnn, Finset.inter_comm]

private lemma ratio_nonneg (a k : ℕ) : 0 ≤ (a : ℝ) / k := by exact by positivity

private lemma ratio_le_one (a k : ℕ) (h : (a : ℝ) ≤ k) : (a : ℝ) / k ≤ 1 := by exact div_le_one_of_le₀ h (by linarith)

private lemma ratio_unit (a k : ℕ) (h : a ≤ k) :
    0 ≤ (a : ℝ) / k ∧ (a : ℝ) / k ≤ 1 := by exact ⟨ratio_nonneg a k, ratio_le_one a k (Nat.cast_le.2 h)⟩

private lemma card_inter_le_of {α : Type*} [DecidableEq α] (k : ℕ) (A B : Finset α) (h : A.card = k) :
    (A ∩ B).card ≤ k := by
      subst h
      simp only [Finset.card_le_card, Finset.inter_subset_left]

/-- If one of the two neighbor sets has exactly `k` points, the overlap lies in `[0, 1]`. -/
theorem mutualKnn_mem_unit_interval {α : Type*} [DecidableEq α] (k : ℕ)
    (Nf Ng : Finset α) (hf : Nf.card = k) :
    0 ≤ mutualKnn k Nf Ng ∧ mutualKnn k Nf Ng ≤ 1 := by exact ⟨(ratio_unit _ k (card_inter_le_of k Nf Ng hf)).1, (ratio_unit _ k (card_inter_le_of k Nf Ng hf)).2⟩

private lemma inter_eq_left_of_card {α : Type*} [DecidableEq α] (A B : Finset α)
    (h : A.card ≤ (A ∩ B).card) : A ∩ B = A := by exact Finset.eq_of_subset_of_card_le Finset.inter_subset_left h

private lemma inter_eq_right_of_card {α : Type*} [DecidableEq α] (A B : Finset α)
    (h : B.card ≤ (A ∩ B).card) : A ∩ B = B := by exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right h

private lemma eq_of_inter {α : Type*} [DecidableEq α] (A B : Finset α) (h₁ : A ∩ B = A)
    (h₂ : A ∩ B = B) : A = B := by classical grind

private lemma eq_of_card_inter_eq {α : Type*} [DecidableEq α] (A B : Finset α)
    (h : A.card ≤ (A ∩ B).card) (h' : B.card ≤ (A ∩ B).card) : A = B := by exact eq_of_inter A B (inter_eq_left_of_card A B h) (inter_eq_right_of_card A B h')

private lemma eq_of_card_inter {α : Type*} [DecidableEq α] (k : ℕ) (Nf Ng : Finset α)
    (hf : Nf.card = k) (hg : Ng.card = k) (h : (Nf ∩ Ng).card = k) : Nf = Ng := by exact eq_of_card_inter_eq Nf Ng (by omega) (by omega)

private lemma ratio_one_real (a k : ℝ) (hk : k ≠ 0) : a / k = 1 ↔ a = k := by exact div_eq_one_iff_eq ‹_›

private lemma ratio_one (a k : ℕ) (hk : 0 < k) : (a : ℝ) / k = 1 ↔ a = k := by
  constructor
  · intro h
    exact Nat.cast_inj.mp ((ratio_one_real ↑a ↑k (Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp (LT.lt.ne' hk)))).mp h)
  · intro h
    subst h
    field_simp

private lemma mutualKnn_one_iff_card {α : Type*} [DecidableEq α] (k : ℕ) (hk : 0 < k) (A B : Finset α) :
    mutualKnn k A B = 1 ↔ (A ∩ B).card = k := by apply ratio_one; assumption

private lemma card_inter_of_eq {α : Type*} [DecidableEq α] (k : ℕ) (A B : Finset α) (hA : A.card = k)
    (h : A = B) : (A ∩ B).card = k := by
      subst hA
      subst h
      simp [Finset.inter_self]

private lemma card_inter_iff {α : Type*} [DecidableEq α] (k : ℕ) (A B : Finset α) (hA : A.card = k)
    (hB : B.card = k) : (A ∩ B).card = k ↔ A = B := by
      constructor
      · aesop (add safe eq_of_card_inter)
      · intro h
        subst hA
        subst h
        simp only [card_inter_of_eq]

private lemma iff_glue (p q r : Prop) (h : p ↔ q) (h' : q ↔ r) : p ↔ r := by
  constructor
  · intro h1
    exact of_eq_true (Eq.trans (Eq.symm (propext h')) (Eq.trans (Eq.symm (propext h)) (eq_true h1)))
  · intro h1
    exact of_eq_true (Eq.trans (propext h) (Eq.trans (propext h') (eq_true h1)))

/-- The overlap is `1` exactly for equal neighbor sets. -/
theorem mutualKnn_eq_one_iff {α : Type*} [DecidableEq α] (k : ℕ) (hk : 0 < k)
    (Nf Ng : Finset α) (hf : Nf.card = k) (hg : Ng.card = k) :
    mutualKnn k Nf Ng = 1 ↔ Nf = Ng := by exact iff_glue _ _ _ (mutualKnn_one_iff_card k hk Nf Ng) (card_inter_iff k Nf Ng hf hg)

/-! ### Invariance under strictly monotone distance warps -/

/-- `y` is strictly closer to `x` than `z` is. -/
def IsCloserThan {α : Type*} (dist : α → α → ℝ) (x y z : α) : Prop := dist x y < dist x z

/-- Number of points of `U` strictly closer to `x` than `y`. -/
noncomputable def rankCount {α : Type*} (U : Finset α) (dist : α → α → ℝ) (x y : α) : ℕ := by
  classical exact (U.filter fun z => IsCloserThan dist x z y).card

/-- Ordinal `k`-nearest neighbors of `x` in `U`: other points with fewer than `k` strictly closer
competitors. Ties at the border are all included. -/
noncomputable def knnSet {α : Type*} [DecidableEq α] (k : ℕ) (U : Finset α) (dist : α → α → ℝ)
    (x : α) : Finset α := (U.erase x).filter fun y => rankCount (U.erase x) dist x y < k

private lemma warp_lt_base {ψ : ℝ → ℝ} (hψ : StrictMono ψ) (a b : ℝ) : ψ a < ψ b ↔ a < b := by exact StrictMono.lt_iff_lt ‹_›

private lemma lt_iff_of_values {a b c d : ℝ} {P : Prop} (h1 : a = c) (h2 : b = d) (h : c < d ↔ P) : a < b ↔ P := by
  constructor
  · intro h3
    subst h1
    subst h2
    exact of_eq_true (Eq.trans (Eq.symm (propext h)) (eq_true h3))
  · intro h3
    subst h1
    subst h2
    exact of_eq_true (Eq.trans (propext h) (eq_true h3))

private lemma warp_lt {α : Type*} (distf distg : α → α → ℝ) (ψ : ℝ → ℝ)
    (hψ : StrictMono ψ) (h : ∀ x y, distg x y = ψ (distf x y)) (x y z : α) :
    distg x y < distg x z ↔ distf x y < distf x z := by exact lt_iff_of_values (h x y) (h x z) (warp_lt_base hψ _ _)

/-- A strictly monotone warp keeps every comparison. -/
theorem isCloserThan_warp_iff {α : Type*} (distf distg : α → α → ℝ) (ψ : ℝ → ℝ)
    (hψ : StrictMono ψ) (h : ∀ x y, distg x y = ψ (distf x y)) (x y z : α) :
    IsCloserThan distg x y z ↔ IsCloserThan distf x y z := by apply warp_lt <;> assumption

private lemma rel_ext_three {α : Type*} (R T : α → α → α → Prop) (h : ∀ x y z, R x y z ↔ T x y z) : R = T := by
  funext x x1 x2
  simp [h]

private lemma isCloserThan_warp_eq {α : Type*} (distf distg : α → α → ℝ) (ψ : ℝ → ℝ)
    (hψ : StrictMono ψ) (h : ∀ x y, distg x y = ψ (distf x y)) :
    IsCloserThan distg = IsCloserThan distf := by exact rel_ext_three _ _ (isCloserThan_warp_iff distf distg ψ hψ h)

/-- `rankCount` as a function of the comparison relation alone. -/
noncomputable def rankOf {α : Type*} (U : Finset α) (R : α → α → α → Prop) (x y : α) : ℕ := by
  classical exact (U.filter fun z => R x z y).card

private lemma rankCount_eq_rankOf {α : Type*} (U : Finset α) (dist : α → α → ℝ) (x y : α) :
    rankCount U dist x y = rankOf U (IsCloserThan dist) x y := by
      (
        unfold rankCount rankOf
        omega
      )

private lemma rankCount_of_eq {α : Type*} (U : Finset α) (distf distg : α → α → ℝ)
    (e : IsCloserThan distg = IsCloserThan distf) (x y : α) :
    rankCount U distg x y = rankCount U distf x y := by
      rw [rankCount_eq_rankOf]
      aesop (add safe rankCount_eq_rankOf)

/-- A strictly monotone warp keeps every rank count. -/
theorem rankCount_warp {α : Type*} (U : Finset α) (distf distg : α → α → ℝ) (ψ : ℝ → ℝ)
    (hψ : StrictMono ψ) (h : ∀ x y, distg x y = ψ (distf x y)) (x y : α) :
    rankCount U distg x y = rankCount U distf x y := by exact rankCount_of_eq U distf distg (isCloserThan_warp_eq distf distg ψ hψ h) x y

private lemma knnSet_of_eq {α : Type*} [DecidableEq α] (k : ℕ) (U : Finset α) (distf distg : α → α → ℝ)
    (e : ∀ V x y, rankCount V distg x y = rankCount V distf x y) (x : α) :
    knnSet k U distg x = knnSet k U distf x := by simp [knnSet, e]

/-- A strictly monotone warp keeps every ordinal neighborhood. -/
theorem knnSet_warp {α : Type*} [DecidableEq α] (k : ℕ) (U : Finset α) (distf distg : α → α → ℝ)
    (ψ : ℝ → ℝ) (hψ : StrictMono ψ) (h : ∀ x y, distg x y = ψ (distf x y)) (x : α) :
    knnSet k U distg x = knnSet k U distf x := by exact knnSet_of_eq k U distf distg (fun V => rankCount_warp V distf distg ψ hψ h) x

private lemma mutualKnn_self {α : Type*} [DecidableEq α] (k : ℕ) (hk : 0 < k) (A : Finset α)
    (hA : A.card = k) : mutualKnn k A A = 1 := by
      subst hA
      rw [PlatonicRep.ViewTopology.mutualKnn]
      aesop (add safe PlatonicRep.ViewTopology.mutualKnn)

private lemma mutualKnn_congr_right {α : Type*} [DecidableEq α] (k : ℕ) (A B : Finset α) (h : B = A) :
    mutualKnn k A B = mutualKnn k A A := by apply congrArg; assumption

private lemma mutualKnn_of_eq {α : Type*} [DecidableEq α] (k : ℕ) (hk : 0 < k) (A B : Finset α)
    (hA : A.card = k) (h : B = A) : mutualKnn k A B = 1 := by exact Eq.trans (mutualKnn_congr_right k A B h) (mutualKnn_self k hk A hA)

/-- Perfect mutual-kNN alignment under any strictly monotone warp, if the neighborhood has exactly
`k` points, that is, without a tie at the border. -/
theorem mutualKnn_warp_eq_one {α : Type*} [DecidableEq α] (k : ℕ) (hk : 0 < k) (U : Finset α)
    (distf distg : α → α → ℝ) (ψ : ℝ → ℝ) (hψ : StrictMono ψ)
    (h : ∀ x y, distg x y = ψ (distf x y)) (x : α) (hcard : (knnSet k U distf x).card = k) :
    mutualKnn k (knnSet k U distf x) (knnSet k U distg x) = 1 := by exact mutualKnn_of_eq k hk _ _ hcard (knnSet_warp k U distf distg ψ hψ h x)

/-! ### Separation of ordinal and metric alignment -/

/-- Three collinear points `0, 1, 3`. -/
def lineF : Rep (Fin 3) 1 := ![![0], ![1], ![3]]

/-- Three collinear points `0, 1, 4`. -/
def lineG : Rep (Fin 3) 1 := ![![0], ![1], ![4]]

/-- Squared distances of `0, 1, 3`. -/
def tableF : Fin 3 → Fin 3 → ℕ := ![![0, 1, 9], ![1, 0, 4], ![9, 4, 0]]

/-- Squared distances of `0, 1, 4`. -/
def tableG : Fin 3 → Fin 3 → ℕ := ![![0, 1, 16], ![1, 0, 9], ![16, 9, 0]]

private lemma dot_fin_one (u v : Fin 1 → ℝ) : u ⬝ᵥ v = u 0 * v 0 := by apply Finset.sum_singleton

private lemma repDistSq_one (f : Rep (Fin 3) 1) (i j : Fin 3) :
    repDistSq f i j = (f i 0 - f j 0) ^ 2 := by simp only [repDistSq, dot_fin_one, Pi.sub_apply, pow_two]

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
  intro i
  apply Or.rotate; omega

private lemma lineF_int2 (i : Fin 3) (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    lineF i 0 = (((![0, 1, 3] : Fin 3 → ℤ) i : ℤ) : ℝ) := by aesop (add safe lineF)

private lemma lineF_int (i : Fin 3) : lineF i 0 = (((![0, 1, 3] : Fin 3 → ℤ) i : ℤ) : ℝ) := by exact lineF_int2 i (fin3_cases i)

private lemma lineG_int2 (i : Fin 3) (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    lineG i 0 = (((![0, 1, 4] : Fin 3 → ℤ) i : ℤ) : ℝ) := by aesop (add safe lineG)

private lemma lineG_int (i : Fin 3) : lineG i 0 = (((![0, 1, 4] : Fin 3 → ℤ) i : ℤ) : ℝ) := by exact lineG_int2 i (fin3_cases i)

private lemma tableF_int2 (i j : Fin 3) (hi : i = 0 ∨ i = 1 ∨ i = 2) (hj : j = 0 ∨ j = 1 ∨ j = 2) :
    ((![0, 1, 3] : Fin 3 → ℤ) i - (![0, 1, 3] : Fin 3 → ℤ) j) ^ 2 = (tableF i j : ℤ) := by aesop (add safe PlatonicRep.ViewTopology.tableF)

private lemma tableF_int (i j : Fin 3) :
    ((![0, 1, 3] : Fin 3 → ℤ) i - (![0, 1, 3] : Fin 3 → ℤ) j) ^ 2 = (tableF i j : ℤ) := by exact tableF_int2 i j (fin3_cases i) (fin3_cases j)

private lemma tableG_int2 (i j : Fin 3) (hi : i = 0 ∨ i = 1 ∨ i = 2) (hj : j = 0 ∨ j = 1 ∨ j = 2) :
    ((![0, 1, 4] : Fin 3 → ℤ) i - (![0, 1, 4] : Fin 3 → ℤ) j) ^ 2 = (tableG i j : ℤ) := by aesop (add safe PlatonicRep.ViewTopology.tableG)

private lemma tableG_int (i j : Fin 3) :
    ((![0, 1, 4] : Fin 3 → ℤ) i - (![0, 1, 4] : Fin 3 → ℤ) j) ^ 2 = (tableG i j : ℤ) := by exact tableG_int2 i j (fin3_cases i) (fin3_cases j)

private lemma sq_cast (a b : ℤ) (n : ℕ) (x y : ℝ) (hx : x = (a : ℝ)) (hy : y = (b : ℝ))
    (h : (a - b) ^ 2 = (n : ℤ)) : (x - y) ^ 2 = (n : ℝ) := by
      subst hx
      subst hy
      norm_cast at *

private lemma dist_of_sq (f : Rep (Fin 3) 1) (i j : Fin 3) (r : ℝ)
    (e : repDistSq f i j = (f i 0 - f j 0) ^ 2) (h : (f i 0 - f j 0) ^ 2 = r) :
    repDistSq f i j = r := by exact Eq.trans e h

private lemma lineF_sq (i j : Fin 3) : (lineF i 0 - lineF j 0) ^ 2 = (tableF i j : ℝ) := by exact sq_cast _ _ _ _ _ (lineF_int i) (lineF_int j) (tableF_int i j)

private lemma repDistSq_lineF (i j : Fin 3) : repDistSq lineF i j = (tableF i j : ℝ) := by exact dist_of_sq _ i j _ (repDistSq_one _ i j) (lineF_sq i j)

private lemma lineG_sq (i j : Fin 3) : (lineG i 0 - lineG j 0) ^ 2 = (tableG i j : ℝ) := by exact sq_cast _ _ _ _ _ (lineG_int i) (lineG_int j) (tableG_int i j)

private lemma repDistSq_lineG (i j : Fin 3) : repDistSq lineG i j = (tableG i j : ℝ) := by exact dist_of_sq _ i j _ (repDistSq_one _ i j) (lineG_sq i j)

/-- Common rank of the pair `(i, j)` among the four distance values. -/
def pairRank : Fin 3 → Fin 3 → Fin 4 := ![![0, 1, 3], ![1, 0, 2], ![3, 2, 0]]

private lemma tableF_rank_fun : tableF = fun i j => ![0, 1, 4, 9] (pairRank i j) := by
  funext i
  fin_cases i <;> (funext i; fin_cases i <;> rfl)

private lemma tableG_rank_fun : tableG = fun i j => ![0, 1, 9, 16] (pairRank i j) := by
  funext i
  fin_cases i <;> (funext i; fin_cases i <;> rfl)

private lemma tableF_rank (i j : Fin 3) : tableF i j = ![0, 1, 4, 9] (pairRank i j) := by simp [tableF_rank_fun]

private lemma tableG_rank (i j : Fin 3) : tableG i j = ![0, 1, 9, 16] (pairRank i j) := by simp [tableG_rank_fun]

private lemma rank_order : ∀ a b : Fin 4,
    (![0, 1, 4, 9] : Fin 4 → ℕ) a < (![0, 1, 4, 9] : Fin 4 → ℕ) b ↔
      (![0, 1, 9, 16] : Fin 4 → ℕ) a < (![0, 1, 9, 16] : Fin 4 → ℕ) b := by simp [Fin.forall_fin_succ]

private lemma table_order (i j k l : Fin 3) : tableF i j < tableF k l ↔ tableG i j < tableG k l := by
  simp only [tableF_rank, tableG_rank, rank_order]

private lemma cast_order (i j k l : Fin 3) :
    (tableF i j : ℝ) < (tableF k l : ℝ) ↔ (tableG i j : ℝ) < (tableG k l : ℝ) := by simp only [Nat.cast_lt, table_order]

/-- All strict comparisons between pairwise distances agree. -/
theorem line_ordinal_agreement (i j k l : Fin 3) :
    repDistSq lineF i j < repDistSq lineF k l ↔ repDistSq lineG i j < repDistSq lineG k l := by
  simp only [repDistSq_lineF, repDistSq_lineG, cast_order]

private lemma lineF_coords : lineF 0 0 = 0 ∧ lineF 1 0 = 1 ∧ lineF 2 0 = 3 := by simp [lineF]

private lemma lineG_coords : lineG 0 0 = 0 ∧ lineG 1 0 = 1 ∧ lineG 2 0 = 4 := by simp [lineG]

private lemma lF01 : repDistSq lineF 0 1 = 1 := by
  simp only [repDistSq_one]
  simp [lineF_coords]

private lemma lF12 : repDistSq lineF 1 2 = 4 := by
  rw [repDistSq_one]
  simp only [lineF_coords]
  norm_num

private lemma lG01 : repDistSq lineG 0 1 = 1 := by
  simp only [repDistSq_one]
  simp [lineG_coords]

private lemma lG12 : repDistSq lineG 1 2 = 9 := by
  rw [repDistSq_one]
  simp only [lineG_coords]
  norm_num

private lemma scale_absurd (c a b p q : ℝ) (ha : a = 1) (hb : b = 4) (hp : p = 1) (hq : q = 9)
    (h₁ : p = c * a) (h₂ : q = c * b) : False := by exact one_ne_zero (α := ℝ) (by linear_combination -(4 / 5 * c) * ha + 1 / 5 * c * hb + 4 / 5 * hp - 1 / 5 * hq - 4 / 5 * h₁ + 1 / 5 * h₂)

private lemma proportional_absurd (c : ℝ) (h : ∀ i j, repDistSq lineG i j = c * repDistSq lineF i j) :
    False := by exact scale_absurd c _ _ _ _ lF01 lF12 lG01 lG12 (h _ _) (h _ _)

/-- No positive factor scales all squared distances of `0, 1, 3` to those of `0, 1, 4`. -/
theorem line_not_proportional :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ i j, repDistSq lineG i j = c * repDistSq lineF i j := by
      intro h
      obtain ⟨c, hw⟩ := h
      obtain ⟨hwa, hwb⟩ := hw
      exact proportional_absurd ‹_› ‹_›

private lemma similarity_sub {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (b u v : Fin d → ℝ) :
    (c • (Q *ᵥ u) + b) - (c • (Q *ᵥ v) + b) = c • (Q *ᵥ (u - v)) := by
      simp only [mulVec_sub]
      module

private lemma smul_dot_self {d : ℕ} (c : ℝ) (w : Fin d → ℝ) :
    (c • w) ⬝ᵥ (c • w) = c ^ 2 * (w ⬝ᵥ w) := by
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring1

private lemma mulVec_dotProduct_mulVec {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1)
    (u v : Fin d → ℝ) : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by simp_all [dotProduct_mulVec, vecMul_mulVec]

private lemma orth_dot_self {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (w : Fin d → ℝ) :
    (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w := by exact mulVec_dotProduct_mulVec Q hQ w w

private lemma sgA {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) (e : x = c • y) : x ⬝ᵥ x = c ^ 2 * (y ⬝ᵥ y) := by
  subst e
  apply smul_dot_self

private lemma sgB {d : ℕ} (s : ℝ) (x y w : Fin d → ℝ) (e : x ⬝ᵥ x = s * (y ⬝ᵥ y)) (o : y ⬝ᵥ y = w ⬝ᵥ w) :
    x ⬝ᵥ x = s * (w ⬝ᵥ w) := by simp only [e, o]

private lemma sim_glue2 {d : ℕ} (c : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (x w : Fin d → ℝ)
    (e : x = c • (Q *ᵥ w)) : x ⬝ᵥ x = c ^ 2 * (w ⬝ᵥ w) := by exact sgB _ x _ w (sgA c x _ e) (orth_dot_self Q hQ w)

private lemma sim_dist {d : ℕ} (f g : Rep (Fin 3) d) (c : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1)
    (i j : Fin 3) (e : g i - g j = c • (Q *ᵥ (f i - f j))) :
    repDistSq g i j = c ^ 2 * repDistSq f i j := by exact sim_glue2 c Q hQ _ _ e

private lemma sub_glue {d : ℕ} (x y x' y' r : Fin d → ℝ) (hx : x = x') (hy : y = y') (h : x' - y' = r) :
    x - y = r := by exact Eq.trans (Eq.trans (congrArg (fun x => x - y) hx) (congrArg (fun x => x' - x) (Eq.symm (Eq.symm hy)))) h

private lemma sim_diff {d : ℕ} (f g : Rep (Fin 3) d) (Q : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (b : Fin d → ℝ)
    (h : ∀ i, g i = c • (Q *ᵥ f i) + b) (i j : Fin 3) :
    g i - g j = c • (Q *ᵥ (f i - f j)) := by exact sub_glue _ _ _ _ _ (h i) (h j) (similarity_sub Q c b _ _)

private lemma similarity_repDistSq {d : ℕ} (f g : Rep (Fin 3) d) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Qᵀ * Q = 1) (c : ℝ) (b : Fin d → ℝ) (h : ∀ i, g i = c • (Q *ᵥ f i) + b) (i j : Fin 3) :
    repDistSq g i j = c ^ 2 * repDistSq f i j := by exact sim_dist f g c Q hQ i j (sim_diff f g Q c b h i j)

private lemma sim_all (c : ℝ) (Q : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ) (hQ : Qᵀ * Q = 1)
    (h : ∀ i, lineG i = c • (Q *ᵥ lineF i) + b) :
    ∀ i j, repDistSq lineG i j = c ^ 2 * repDistSq lineF i j := by apply similarity_repDistSq <;> assumption

private lemma similarity_absurd (c : ℝ) (Q : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ) (hQ : Qᵀ * Q = 1)
    (h : ∀ i, lineG i = c • (Q *ᵥ lineF i) + b) : False := by exact proportional_absurd _ (sim_all c Q b hQ h)

private lemma sim_absurd_all : ∀ (c : ℝ) (Q : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ),
    (0 < c ∧ Qᵀ * Q = 1 ∧ ∀ i, lineG i = c • (Q *ᵥ lineF i) + b) → False := by
      (
        intro c Q b a
        exact similarity_absurd c Q b a.2.1 a.2.2
      )

private lemma sim_exF (h : ∃ (c : ℝ) (Q : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ),
      0 < c ∧ Qᵀ * Q = 1 ∧ ∀ i, lineG i = c • (Q *ᵥ lineF i) + b) : False := by
        (
          obtain ⟨c, Q, b, h1, h2, h3⟩ := h
          exact PlatonicRep.ViewTopology.sim_absurd_all c Q b ⟨h1, h2, h3⟩
        )

/-- No rotation, positive scale and shift maps one configuration to the other. -/
theorem line_no_similarity :
    ¬ ∃ (c : ℝ) (Q : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ),
      0 < c ∧ Qᵀ * Q = 1 ∧ ∀ i, lineG i = c • (Q *ᵥ lineF i) + b := by exact sim_exF

private lemma gram_one (f : Rep (Fin 3) 1) (i j : Fin 3) : gramMatrixFin f i j = f i 0 * f j 0 := by exact dot_fin_one _ _

private lemma center_three (K : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    centerMatrix K i j = K i j - (K i 0 + K i 1 + K i 2) / ((3 : ℕ) : ℝ)
      - (K 0 j + K 1 j + K 2 j) / ((3 : ℕ) : ℝ)
      + (K 0 0 + K 0 1 + K 0 2 + (K 1 0 + K 1 1 + K 1 2) + (K 2 0 + K 2 1 + K 2 2))
        / ((3 : ℕ) : ℝ) ^ 2 := by simp only [centerMatrix, Fin.sum_univ_three, of_apply]

private lemma center_gram_expand (f : Rep (Fin 3) 1) (i j : Fin 3) :
    centerMatrix (gramMatrixFin f) i j =
      f i 0 * f j 0 - (f i 0 * f 0 0 + f i 0 * f 1 0 + f i 0 * f 2 0) / ((3 : ℕ) : ℝ)
        - (f 0 0 * f j 0 + f 1 0 * f j 0 + f 2 0 * f j 0) / ((3 : ℕ) : ℝ)
        + (f 0 0 * f 0 0 + f 0 0 * f 1 0 + f 0 0 * f 2 0
          + (f 1 0 * f 0 0 + f 1 0 * f 1 0 + f 1 0 * f 2 0)
          + (f 2 0 * f 0 0 + f 2 0 * f 1 0 + f 2 0 * f 2 0)) / ((3 : ℕ) : ℝ) ^ 2 := by simp only [center_three, gram_one]

private lemma center_ring2 (a b c x y z : ℝ)
    (h : z = x * y - (x * a + x * b + x * c) / ((3 : ℕ) : ℝ) - (a * y + b * y + c * y) / ((3 : ℕ) : ℝ)
      + (a * a + a * b + a * c + (b * a + b * b + b * c) + (c * a + c * b + c * c))
        / ((3 : ℕ) : ℝ) ^ 2) : z = (x - (a + b + c) / 3) * (y - (a + b + c) / 3) := by linear_combination h

private lemma center_gram_one (f : Rep (Fin 3) 1) (i j : Fin 3) :
    centerMatrix (gramMatrixFin f) i j =
      (f i 0 - (f 0 0 + f 1 0 + f 2 0) / 3) * (f j 0 - (f 0 0 + f 1 0 + f 2 0) / 3) := by exact center_ring2 _ _ _ _ _ _ (center_gram_expand f i j)

private lemma frob_three (K L : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner K L = K 0 0 * L 0 0 + K 0 1 * L 0 1 + K 0 2 * L 0 2
      + (K 1 0 * L 1 0 + K 1 1 * L 1 1 + K 1 2 * L 1 2)
      + (K 2 0 * L 2 0 + K 2 1 * L 2 1 + K 2 2 * L 2 2) := by simp only [PlatonicRep.ViewTopology.frobInner, Fin.sum_univ_three]

private lemma frob_outer_ring2 (a b c x y z w : ℝ)
    (h : w = a * a * (x * x) + a * b * (x * y) + a * c * (x * z)
      + (b * a * (y * x) + b * b * (y * y) + b * c * (y * z))
      + (c * a * (z * x) + c * b * (z * y) + c * c * (z * z))) :
    w = (a * x + b * y + c * z) ^ 2 := by linear_combination h

private lemma frob_expl_sub (p q : Fin 3 → ℝ) :
    frobInner (Matrix.of fun i j => p i * p j) (Matrix.of fun i j => q i * q j) =
      p 0 * p 0 * (q 0 * q 0) + p 0 * p 1 * (q 0 * q 1) + p 0 * p 2 * (q 0 * q 2)
      + (p 1 * p 0 * (q 1 * q 0) + p 1 * p 1 * (q 1 * q 1) + p 1 * p 2 * (q 1 * q 2))
      + (p 2 * p 0 * (q 2 * q 0) + p 2 * p 1 * (q 2 * q 1) + p 2 * p 2 * (q 2 * q 2)) := by exact frob_three _ _

private lemma frob_expl (p q : Fin 3 → ℝ) :
    frobInner (Matrix.of fun i j => p i * p j) (Matrix.of fun i j => q i * q j) =
      (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) ^ 2 := by exact frob_outer_ring2 _ _ _ _ _ _ _ (frob_expl_sub p q)

/-- Centered coordinates of three points on a line. -/
noncomputable def lineCenter (f : Rep (Fin 3) 1) (i : Fin 3) : ℝ :=
  f i 0 - (f 0 0 + f 1 0 + f 2 0) / 3

private lemma center_gram_outer (f : Rep (Fin 3) 1) :
    ∀ i j, centerMatrix (gramMatrixFin f) i j = lineCenter f i * lineCenter f j := by apply center_gram_one

private lemma center_gram_of (f : Rep (Fin 3) 1) :
    centerMatrix (gramMatrixFin f) = Matrix.of fun i j => lineCenter f i * lineCenter f j := by aesop (add safe center_gram_outer)

private lemma frob_congr (K L A B : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (hK : K = A) (hL : L = B)
    (h : frobInner A B = r) : frobInner K L = r := by
      subst hK
      subst hL
      subst h
      exact Eq.refl (frobInner K L)

private lemma frob_center_vec (f g : Rep (Fin 3) 1) :
    frobInner (centerMatrix (gramMatrixFin f)) (centerMatrix (gramMatrixFin g)) =
      (lineCenter f 0 * lineCenter g 0 + lineCenter f 1 * lineCenter g 1
        + lineCenter f 2 * lineCenter g 2) ^ 2 := by exact frob_congr _ _ _ _ _ (center_gram_of f) (center_gram_of g) (frob_expl _ _)

private lemma frobv_FG :
    frobInner (centerMatrix (gramMatrixFin lineF)) (centerMatrix (gramMatrixFin lineG)) =
      (((0 - (0 + 1 + 3) / 3) * (0 - (0 + 1 + 4) / 3))
        + ((1 - (0 + 1 + 3) / 3) * (1 - (0 + 1 + 4) / 3))
        + ((3 - (0 + 1 + 3) / 3) * (4 - (0 + 1 + 4) / 3)) : ℝ) ^ 2 := by exact frob_center_vec _ _

private lemma frobv_FF :
    frobInner (centerMatrix (gramMatrixFin lineF)) (centerMatrix (gramMatrixFin lineF)) =
      (((0 - (0 + 1 + 3) / 3) * (0 - (0 + 1 + 3) / 3))
        + ((1 - (0 + 1 + 3) / 3) * (1 - (0 + 1 + 3) / 3))
        + ((3 - (0 + 1 + 3) / 3) * (3 - (0 + 1 + 3) / 3)) : ℝ) ^ 2 := by exact frob_center_vec _ _

private lemma frobv_GG :
    frobInner (centerMatrix (gramMatrixFin lineG)) (centerMatrix (gramMatrixFin lineG)) =
      (((0 - (0 + 1 + 4) / 3) * (0 - (0 + 1 + 4) / 3))
        + ((1 - (0 + 1 + 4) / 3) * (1 - (0 + 1 + 4) / 3))
        + ((4 - (0 + 1 + 4) / 3) * (4 - (0 + 1 + 4) / 3)) : ℝ) ^ 2 := by exact frob_center_vec _ _

private lemma frob_line_FG :
    frobInner (centerMatrix (gramMatrixFin lineF)) (centerMatrix (gramMatrixFin lineG)) = 361 / 9 := by
  rw [frobv_FG]; ring

private lemma frob_line_FF :
    frobInner (centerMatrix (gramMatrixFin lineF)) (centerMatrix (gramMatrixFin lineF)) = 196 / 9 := by
  rw [frobv_FF]; ring

private lemma frob_line_GG :
    frobInner (centerMatrix (gramMatrixFin lineG)) (centerMatrix (gramMatrixFin lineG)) = 676 / 9 := by
  rw [PlatonicRep.ViewTopology.frobv_GG]; ring

private lemma sqrt_line : √((196 / 9 : ℝ) * (676 / 9)) = 364 / 9 := by exact by linarith

private lemma cka_ratio : (361 / 9 : ℝ) / (364 / 9) = 361 / 364 := by norm_num

private lemma line_cka_value : cka (gramMatrixFin lineF) (gramMatrixFin lineG) = 361 / 364 := by simp only [PlatonicRep.ViewTopology.cka, PlatonicRep.ViewTopology.frob_line_FG, PlatonicRep.ViewTopology.frob_line_FF, PlatonicRep.ViewTopology.frob_line_GG, PlatonicRep.ViewTopology.sqrt_line, PlatonicRep.ViewTopology.cka_ratio]

/-- CKA of the two configurations is strictly between `0` and `1`. -/
theorem line_cka_lt_one :
    0 < cka (gramMatrixFin lineF) (gramMatrixFin lineG) ∧
      cka (gramMatrixFin lineF) (gramMatrixFin lineG) < 1 := by
        refine ⟨?_, ?_⟩
        · simp [line_cka_value]
        · linarith [line_cka_value]

private lemma line_cka_lt : cka (gramMatrixFin lineF) (gramMatrixFin lineG) < 1 := by linarith [line_cka_value]

/-- **Ordinal alignment without isometry.** Some pair of configurations agrees on every distance
comparison, although no positive scale matches the distances and CKA stays below `1`. -/
theorem ordinal_alignment_without_isometry :
    ∃ f g : Rep (Fin 3) 1,
      (∀ i j k l, repDistSq f i j < repDistSq f k l ↔ repDistSq g i j < repDistSq g k l) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∀ i j, repDistSq g i j = c * repDistSq f i j) ∧
      (¬ ∃ (c : ℝ) (Q : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ),
        0 < c ∧ Qᵀ * Q = 1 ∧ ∀ i, g i = c • (Q *ᵥ f i) + b) ∧
      cka (gramMatrixFin f) (gramMatrixFin g) < 1 := by exact ⟨_, _, line_ordinal_agreement, line_not_proportional, line_no_similarity, line_cka_lt⟩

private lemma tie_a : repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 0 1 = 1 := by simp [repDistSq_one]

private lemma tie_b0 : ((1 : ℝ) - 2) ^ 2 = 1 := by norm_num

private lemma tie_b1 : repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 1 2 = ((1 : ℝ) - 2) ^ 2 := by exact repDistSq_one _ _ _

private lemma tie_b : repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 1 2 = 1 := by simp only [tie_b1, tie_b0]

private lemma tie_c : repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) 0 1 = 1 := by exact lF01

private lemma tie_d : repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) 1 2 = 4 := by exact lF12

private lemma lt_one_one (a b : ℝ) (ha : a = 1) (hb : b = 1) (h : a < b) : False := by
  subst ha
  subst hb
  norm_num at *

private lemma lt_one_four (a b : ℝ) (ha : a = 1) (hb : b = 4) : a < b := by exact lt_of_lt_of_eq (lt_of_eq_of_lt ha (show 1 < 4 from by linarith only)) (Eq.symm hb)

private lemma tie_ab (h : repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 0 1 <
    repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 1 2) : False := by exact lt_one_one _ _ tie_a tie_b h

private lemma tie_cd : repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) 0 1 <
    repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) 1 2 := by exact lt_one_four _ _ tie_c tie_d

private lemma tie_w1 (h : repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 0 1 <
          repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 1 2 ↔
        repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) 0 1 <
          repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) 1 2) :
    repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 0 1 <
          repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 1 2 := by aesop (add safe tie_cd)

private lemma tie_witnessF (h : repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 0 1 <
          repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 1 2 ↔
        repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) 0 1 <
          repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) 1 2) : False := by exact tie_ab (tie_w1 h)

/-- The points `0, 1, 2` and `0, 1, 3` do not separate the two notions: the tie
`|0 - 1| = |1 - 2|` is broken in the second configuration. -/
theorem tie_breaks_ordinal_agreement :
    ¬ ∀ i j k l : Fin 3,
      repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) i j <
          repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) k l ↔
        repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) i j <
          repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) k l := by exact fun h => tie_witnessF (h _ _ _ _)

/-! ### Tie-free neighborhoods -/

private lemma ssubset_of_mem {α : Type*} (A B : Finset α) (h : A ⊆ B) (y : α) (hB : y ∈ B)
    (hA : y ∉ A) : A ⊂ B := by exact (Finset.ssubset_iff_of_subset h).2 ⟨y, hB, hA⟩

private lemma rank_filter_subset {α : Type*} (S : Finset α) (d : α → ℝ) (a b : ℝ) (h : a < b) :
    (S.filter fun z => d z < a) ⊆ S.filter fun z => d z < b := by exact Finset.monotone_filter_right S fun a1 a2 a3 => by linarith

private lemma mem_rank_filter {α : Type*} (S : Finset α) (d : α → ℝ) (y : α) (b : ℝ) (hy : y ∈ S)
    (h : d y < b) : y ∈ S.filter fun z => d z < b := by exact Finset.mem_filter.2 ⟨hy, h⟩

private lemma not_mem_rank_filter {α : Type*} (S : Finset α) (d : α → ℝ) (y : α) :
    y ∉ S.filter fun z => d z < d y := by simp [Finset.mem_filter]

private lemma rank_filter_ssubset {α : Type*} (S : Finset α) (d : α → ℝ) (y y' : α) (hy : y ∈ S)
    (h : d y < d y') : (S.filter fun z => d z < d y) ⊂ S.filter fun z => d z < d y' := by exact ssubset_of_mem _ _ (rank_filter_subset S d _ _ h) y (mem_rank_filter S d y _ hy h) (not_mem_rank_filter S d y)

private lemma rank_card_lt {α : Type*} (S : Finset α) (d : α → ℝ) (y y' : α) (hy : y ∈ S)
    (h : d y < d y') : (S.filter fun z => d z < d y).card < (S.filter fun z => d z < d y').card := by
  exact Finset.card_lt_card (rank_filter_ssubset S d y y' hy h)

private lemma rank_filter_ssubset_self {α : Type*} (S : Finset α) (d : α → ℝ) (y : α) (hy : y ∈ S) :
    (S.filter fun z => d z < d y) ⊂ S := by exact ssubset_of_mem _ S (Finset.filter_subset _ S) y hy (not_mem_rank_filter S d y)

private lemma rank_card_lt_card {α : Type*} (S : Finset α) (d : α → ℝ) (y : α) (hy : y ∈ S) :
    (S.filter fun z => d z < d y).card < S.card := by exact Finset.card_lt_card (rank_filter_ssubset_self S d y hy)

private lemma eq_of_both {α : Type*} {a b c : α} (h1 : a = c) (h2 : b = c) : a = b := by exact Eq.trans h1 h2.symm

private lemma lt_of_values {a b c d : ℝ} (ha : a = c) (hb : b = d) (h : c < d) : a < b := by exact by linarith

private lemma pos_of_value {a b : ℝ} (h : a = b) (hb : 0 < b) : 0 < a := by exact by linarith

private lemma le_of_value {a b c : ℝ} (h : a = b) (hb : b ≤ c) : a ≤ c := by exact by linarith

private lemma by_le_or_lt (u v : ℝ) (P : Prop) (h1 : u ≤ v → P) (h2 : v < u → P) : P := by
  have hcover : u ≤ v ∨ v < u := le_or_gt _ _
  exact hcover.elim h1 h2

private lemma by_eq_or_ne {α : Type*} (u v : α) (P : Prop) (h1 : u = v → P) (h2 : u ≠ v → P) : P := by
  have hcover : u = v ∨ u ≠ v := Classical.em _
  exact hcover.elim h1 h2

private lemma le_of_rank (a b : ℝ) (p q : ℕ) (h3 : b < a → q < p) (h : p = q) : a ≤ b := by aesop (add safe le_of_not_gt)

private lemma prop_of_rank (a b : ℝ) (p q : ℕ) (P : Prop) (h1 : a = b → P) (h2 : a < b → p < q)
    (h3 : b < a → q < p) (h : p = q) : P := by exact h1 (le_antisymm (le_of_rank a b p q h3 h) (le_of_rank b a q p h2 (by omega)))

private lemma card_image_rank {α : Type*} (S : Finset α) (r : α → ℕ)
    (hr : ∀ y ∈ S, ∀ y' ∈ S, r y = r y' → y = y') : (S.image r).card = S.card := by exact Finset.card_image_of_injOn ‹_›

private lemma image_rank_subset {α : Type*} (S : Finset α) (r : α → ℕ)
    (hlt : ∀ y ∈ S, r y < S.card) : S.image r ⊆ Finset.range S.card := by exact Finset.image_subset_iff.2 fun x a => Finset.mem_range.2 (hlt x a)

private lemma range_card_le_image {α : Type*} (S : Finset α) (r : α → ℕ)
    (hr : ∀ y ∈ S, ∀ y' ∈ S, r y = r y' → y = y') :
    (Finset.range S.card).card ≤ (S.image r).card := by
      rw [Finset.card_range]
      linarith [card_image_rank S r hr]

private lemma image_rank_eq_range {α : Type*} (S : Finset α) (r : α → ℕ)
    (hr : ∀ y ∈ S, ∀ y' ∈ S, r y = r y' → y = y') (hlt : ∀ y ∈ S, r y < S.card) :
    S.image r = Finset.range S.card := by exact Finset.eq_of_subset_of_card_le (image_rank_subset S r hlt) (range_card_le_image S r hr)

private lemma image_filter_rank {α : Type*} (S : Finset α) (r : α → ℕ) (k : ℕ) :
    (S.filter fun y => r y < k).image r = (S.image r).filter fun j => j < k := by simp [Finset.filter_image]

private lemma range_filter_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.range n).filter (fun j => j < k) = Finset.range k := by grind (splits := 4) (ematch := 3)

private lemma card_filter_image {α : Type*} (S : Finset α) (r : α → ℕ) (k : ℕ)
    (hr : ∀ y ∈ S, ∀ y' ∈ S, r y = r y' → y = y') :
    ((S.filter fun y => r y < k).image r).card = (S.filter fun y => r y < k).card := by
      apply PlatonicRep.ViewTopology.card_image_rank
      intro y h y' h1 h2
      aesop (add safe PlatonicRep.ViewTopology.card_image_rank)

private lemma filter_congr_set (A B : Finset ℕ) (k : ℕ) (h : A = B) :
    A.filter (fun j => j < k) = B.filter fun j => j < k := by
      subst h
      exact Eq.refl {j ∈ A | j < k}

private lemma trans_three {V : Type*} {a b c d : V} (h1 : a = b) (h2 : b = c) (h3 : c = d) :
    a = d := by exact Eq.trans (Eq.trans h1 h2) h3

private lemma image_filter_eq_range {α : Type*} (S : Finset α) (r : α → ℕ) (k : ℕ) (hk : k ≤ S.card)
    (hr : ∀ y ∈ S, ∀ y' ∈ S, r y = r y' → y = y') (hlt : ∀ y ∈ S, r y < S.card) :
    (S.filter fun y => r y < k).image r = Finset.range k := by exact trans_three (image_filter_rank S r k) (filter_congr_set (Finset.image r S) (Finset.range S.card) k (image_rank_eq_range S r hr hlt)) (range_filter_lt S.card k hk)

private lemma card_eq_of_eq_range (A : Finset ℕ) (k : ℕ) (h : A = Finset.range k) : A.card = k := by
  subst h
  apply Finset.card_range

private lemma card_image_filter_rank {α : Type*} (S : Finset α) (r : α → ℕ) (k : ℕ) (hk : k ≤ S.card)
    (hr : ∀ y ∈ S, ∀ y' ∈ S, r y = r y' → y = y') (hlt : ∀ y ∈ S, r y < S.card) :
    ((S.filter fun y => r y < k).image r).card = k := by exact card_eq_of_eq_range _ k (image_filter_eq_range S r k hk hr hlt)

private lemma eq_of_common {a b c : ℕ} (h1 : a = b) (h2 : a = c) : b = c := by exact by omega

private lemma card_filter_rank {α : Type*} (S : Finset α) (r : α → ℕ) (k : ℕ) (hk : k ≤ S.card)
    (hr : ∀ y ∈ S, ∀ y' ∈ S, r y = r y' → y = y') (hlt : ∀ y ∈ S, r y < S.card) :
    (S.filter fun y => r y < k).card = k := by exact eq_of_common (card_filter_image S r k hr) (card_image_filter_rank S r k hk hr hlt)

private lemma rankCount_strict {α : Type*} (S : Finset α) (dist : α → α → ℝ) (x : α) :
    ∀ y ∈ S, ∀ y' ∈ S, dist x y < dist x y' → rankCount S dist x y < rankCount S dist x y' := by
  (
    intro y a y' a1 a2
    exact rank_card_lt S _ y y' a a2
  )

private lemma rankCount_lt_card {α : Type*} (S : Finset α) (dist : α → α → ℝ) (x : α) :
    ∀ y ∈ S, rankCount S dist x y < S.card := by apply rank_card_lt_card

private lemma rankCount_lt_of_lt {α : Type*} (S : Finset α) (dist : α → α → ℝ) (x y y' : α) (hy : y ∈ S)
    (hy' : y' ∈ S) : dist x y < dist x y' → rankCount S dist x y < rankCount S dist x y' := by apply rankCount_strict <;> assumption

private lemma eq_of_rank {α : Type*} (y y' : α) (a b : ℝ) (p q : ℕ) (h1 : a = b → y = y') (h2 : a < b → p < q)
    (h3 : b < a → q < p) (h : p = q) : y = y' := by apply prop_of_rank <;> assumption

private lemma rankCount_inj_point {α : Type*} (S : Finset α) (dist : α → α → ℝ) (x : α)
    (hd : ∀ y ∈ S, ∀ y' ∈ S, dist x y = dist x y' → y = y') (y y' : α) (hy : y ∈ S) (hy' : y' ∈ S)
    (h : rankCount S dist x y = rankCount S dist x y') : y = y' := by exact hd y hy y' hy' (eq_of_rank _ _ _ _ _ _ (fun a => a) (rankCount_lt_of_lt S dist x y y' hy hy') (rankCount_lt_of_lt S dist x y' y hy' hy) h)

private lemma rankCount_inj {α : Type*} (S : Finset α) (dist : α → α → ℝ) (x : α)
    (hd : ∀ y ∈ S, ∀ y' ∈ S, dist x y = dist x y' → y = y') :
    ∀ y ∈ S, ∀ y' ∈ S, rankCount S dist x y = rankCount S dist x y' → y = y' := by
      (
        intro y a y' a1 a2
        exact rankCount_inj_point S dist x hd y y' a a1 a2
      )

private lemma card_filter_rankCount {α : Type*} (S : Finset α) (dist : α → α → ℝ) (x : α) (k : ℕ)
    (hk : k ≤ S.card) (hd : ∀ y ∈ S, ∀ y' ∈ S, dist x y = dist x y' → y = y') :
    (S.filter fun y => rankCount S dist x y < k).card = k := by exact card_filter_rank S _ k hk (rankCount_inj S dist x hd) (rankCount_lt_card S dist x)

/-- Without ties among the distances from `x`, the ordinal neighborhood has exactly `k` points for
every `k` up to the number of other points. -/
theorem knnSet_card_of_no_ties {α : Type*} [DecidableEq α] (k : ℕ) (U : Finset α)
    (dist : α → α → ℝ) (x : α) (hk : k ≤ (U.erase x).card)
    (hd : ∀ y ∈ U.erase x, ∀ y' ∈ U.erase x, dist x y = dist x y' → y = y') :
    (knnSet k U dist x).card = k := by exact card_filter_rankCount _ dist x k hk hd

/-! ### A tie-free schedule on a line and its high-dimensional copy -/

/-- The points `i + i² / (2 n²)` on a line, for `i = 0, …, n - 1`. The small quadratic term removes
all ties between distances from a common point. -/
noncomputable def scheduleRep (n : ℕ) : Rep (Fin n) 1 :=
  fun i _ => (i : ℝ) + (i : ℝ) ^ 2 / (2 * (n : ℝ) ^ 2)

/-- A one-dimensional representation `f`, scaled by `ε` and put next to a one-hot code of the
input: `i ↦ (eᵢ, ε f(i))` in dimension `n + 1`. -/
noncomputable def onehotRep {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) : Rep (Fin n) (n + 1) :=
  fun i => Fin.snoc (α := fun _ => ℝ) (fun j => if i = j then (1 : ℝ) else 0) (ε * f i 0)

/-- The distance warp of `onehotRep`: the identity up to `0` and `2 + ε² u` above. -/
noncomputable def distWarp (ε u : ℝ) : ℝ := if u ≤ 0 then u else 2 + ε ^ 2 * u

/-- The warp keeps the distance `0`. -/
theorem distWarp_zero (ε : ℝ) : distWarp ε 0 = 0 := by simp [distWarp]

private lemma distWarp_of_nonpos (ε u : ℝ) (hu : u ≤ 0) : distWarp ε u = u := by exact if_pos hu

private lemma distWarp_of_pos (ε u : ℝ) (hu : 0 < u) : distWarp ε u = 2 + ε ^ 2 * u := by
  apply if_neg
  intro h
  exact not_le_of_gt ‹_› ‹_›

private lemma distWarp_lt_nonpos (ε u v : ℝ) (h : u < v) (hv : v ≤ 0) :
    distWarp ε u < distWarp ε v := by
      (
        have h1 := distWarp_of_nonpos ε u (by linarith)
        have h2 := distWarp_of_nonpos ε v hv
        linarith
      )

private lemma distWarp_lt_mixed (ε u v : ℝ) (hu : u ≤ 0) (hv : 0 < v) :
    distWarp ε u < distWarp ε v := by
      (
        have h1 := distWarp_of_nonpos ε u hu
        have h2 := distWarp_of_pos ε v hv
        nlinarith
      )

private lemma affine_lt (ε u v : ℝ) (hε : 0 < ε) (h : u < v) : 2 + ε ^ 2 * u < 2 + ε ^ 2 * v := by
  have key0 : ε ^ 2 * u < ε ^ 2 * v := lt_of_eq_of_lt (by ring1) (lt_of_lt_of_eq (mul_lt_mul_of_pos_left h (show 0 < ε ^ 2 by positivity)) (by ring1))
  have goal' : (2 : ℝ) + ε ^ 2 * u < (2 : ℝ) + ε ^ 2 * v := by linarith only [key0]
  exact lt_of_eq_of_lt (by ring1) (lt_of_lt_of_eq goal' (by ring1))

private lemma distWarp_lt_pos_pos (ε u v : ℝ) (hε : 0 < ε) (h : u < v) (hu : 0 < u) (hv : 0 < v) :
    distWarp ε u < distWarp ε v := by exact lt_of_values (distWarp_of_pos ε u hu) (distWarp_of_pos ε v hv) (affine_lt ε u v hε h)

private lemma distWarp_lt_pos (ε u v : ℝ) (hε : 0 < ε) (h : u < v) (hu : 0 < u) :
    distWarp ε u < distWarp ε v := by exact distWarp_lt_pos_pos ε u v hε h hu (by linarith)

private lemma distWarp_lt_case_nonpos (ε u v : ℝ) (hv : 0 < v) : u ≤ 0 → distWarp ε u < distWarp ε v := by
  (
    intro a
    exact distWarp_lt_mixed ε u v a hv
  )

private lemma distWarp_lt_case_pos (ε u v : ℝ) (hε : 0 < ε) (h : u < v) : 0 < u → distWarp ε u < distWarp ε v := by apply distWarp_lt_pos <;> assumption

private lemma lt_of_cases_zero (u a b : ℝ) (h1 : u ≤ 0 → a < b) (h2 : 0 < u → a < b) : a < b := by apply by_le_or_lt <;> assumption

private lemma distWarp_lt_of_pos_right (ε u v : ℝ) (hε : 0 < ε) (h : u < v) (hv : 0 < v) :
    distWarp ε u < distWarp ε v := by exact lt_of_cases_zero u _ _ (distWarp_lt_case_nonpos ε u v hv) (distWarp_lt_case_pos ε u v hε h)

private lemma distWarp_lt_right_nonpos (ε u v : ℝ) (h : u < v) : v ≤ 0 → distWarp ε u < distWarp ε v := by apply distWarp_lt_nonpos; assumption

private lemma distWarp_lt_right_pos (ε u v : ℝ) (hε : 0 < ε) (h : u < v) :
    0 < v → distWarp ε u < distWarp ε v := by apply distWarp_lt_of_pos_right <;> assumption

private lemma distWarp_lt (ε u v : ℝ) (hε : 0 < ε) (h : u < v) : distWarp ε u < distWarp ε v := by
  exact lt_of_cases_zero v _ _ (distWarp_lt_right_nonpos ε u v h) (distWarp_lt_right_pos ε u v hε h)

private lemma strictMono_of_lt {φ : ℝ → ℝ} (h : ∀ u v, u < v → φ u < φ v) : StrictMono φ := by aesop (add safe StrictMono)

private lemma distWarp_lt_all (ε : ℝ) (hε : 0 < ε) : ∀ u v, u < v → distWarp ε u < distWarp ε v := by
  (
    intro u v a
    exact distWarp_lt ε u v hε a
  )

/-- The warp is strictly monotone for `ε > 0`. -/
theorem distWarp_strictMono (ε : ℝ) (hε : 0 < ε) : StrictMono (distWarp ε) := by exact strictMono_of_lt (distWarp_lt_all ε hε)

private lemma onehot_apply_castSucc {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i j : Fin n) :
    onehotRep f ε i j.castSucc = if i = j then 1 else 0 := by exact Fin.snoc_castSucc _ _ j

private lemma onehot_apply_last {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i : Fin n) :
    onehotRep f ε i (Fin.last n) = ε * f i 0 := by exact Fin.snoc_last _ _

private lemma sum_indicator_mul {n : ℕ} (i j : Fin n) :
    ∑ l, (if i = l then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) =
      if i = j then 1 else 0 := by simp [Finset.sum_ite_eq]

private lemma onehot_dot_split {n : ℕ} (u v : Fin (n + 1) → ℝ) :
    u ⬝ᵥ v = ∑ l : Fin n, u l.castSucc * v l.castSucc + u (Fin.last n) * v (Fin.last n) := by apply Fin.sum_univ_castSucc

private lemma onehot_dot_head {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i j : Fin n) :
    ∑ l : Fin n, onehotRep f ε i l.castSucc * onehotRep f ε j l.castSucc =
      if i = j then 1 else 0 := by simp only [onehot_apply_castSucc, sum_indicator_mul]

private lemma onehot_dot_last {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i j : Fin n) :
    onehotRep f ε i (Fin.last n) * onehotRep f ε j (Fin.last n) = ε ^ 2 * (f i 0 * f j 0) := by
      rw [PlatonicRep.ViewTopology.onehot_apply_last]
      rw [PlatonicRep.ViewTopology.onehot_apply_last]; ring

private lemma onehot_dot {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i j : Fin n) :
    onehotRep f ε i ⬝ᵥ onehotRep f ε j =
      (if i = j then 1 else 0) + ε ^ 2 * (f i 0 * f j 0) := by simp only [onehot_dot_split, onehot_dot_head, onehot_dot_last]

private lemma sub_dot_sub_comm {d : ℕ} (u v : Fin d → ℝ) :
    (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u - 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
      simp only [dotProduct_sub, sub_dotProduct]
      simp only [dotProduct_comm] at *
      ring1

private lemma repDistSq_expand {α : Type*} {d : ℕ} (f : Rep α d) (x y : α) :
    repDistSq f x y = f x ⬝ᵥ f x - 2 * (f x ⬝ᵥ f y) + f y ⬝ᵥ f y := by exact sub_dot_sub_comm _ _

private lemma repDistSq_line {n : ℕ} (f : Rep (Fin n) 1) (i j : Fin n) :
    repDistSq f i j = (f i 0 - f j 0) ^ 2 := by simp only [repDistSq, dot_fin_one, Pi.sub_apply, pow_two]

private lemma onehot_dot_self {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i : Fin n) :
    onehotRep f ε i ⬝ᵥ onehotRep f ε i = 1 + ε ^ 2 * (f i 0 * f i 0) := by simp only [onehot_dot, if_pos]

private lemma onehot_dot_ne {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i j : Fin n) (h : i ≠ j) :
    onehotRep f ε i ⬝ᵥ onehotRep f ε j = ε ^ 2 * (f i 0 * f j 0) := by
      rw [onehot_dot]
      aesop (add safe onehot_dot)

private lemma warp_ring (e p q : ℝ) :
    1 + e * (p * p) - 2 * (e * (p * q)) + (1 + e * (q * q)) = 2 + e * (p - q) ^ 2 := by linarith

private lemma expand_glue {r a b c d e s t : ℝ} (h : r = a - 2 * b + c) (ha : a = d) (hb : b = e) (hc : c = s)
    (ht : d - 2 * e + s = t) : r = t := by exact by linarith

private lemma repDistSq_onehot_ne {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i j : Fin n) (h : i ≠ j) :
    repDistSq (onehotRep f ε) i j = 2 + ε ^ 2 * (f i 0 - f j 0) ^ 2 := by exact expand_glue (repDistSq_expand _ i j) (onehot_dot_self f ε i) (onehot_dot_ne f ε i j h) (onehot_dot_self f ε j) (warp_ring _ _ _)

private lemma sq_pos_of_ne (t : ℝ) (h : t ≠ 0) : 0 < t ^ 2 := by exact sq_pos_of_ne_zero h

private lemma pos_of_eq_sq {r t : ℝ} (h : r = t ^ 2) (ht : t ≠ 0) : 0 < r := by
  subst h
  exact sq_pos_of_ne ‹_› ‹_›

private lemma repDistSq_line_pos {n : ℕ} (f : Rep (Fin n) 1)
    (i j : Fin n) (hf : f i 0 = f j 0 → i = j) (h : i ≠ j) : 0 < repDistSq f i j := by exact pos_of_eq_sq (repDistSq_line f i j) fun h1 => h (hf (sub_eq_zero.1 h1))

private lemma warp_of_value (ε d s : ℝ) (hd : d = s) (hpos : 0 < d) : distWarp ε d = 2 + ε ^ 2 * s := by
  subst hd
  apply distWarp_of_pos; assumption

private lemma line_warp_value {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ)
    (i j : Fin n) (hf : f i 0 = f j 0 → i = j) (h : i ≠ j) :
    distWarp ε (repDistSq f i j) = 2 + ε ^ 2 * (f i 0 - f j 0) ^ 2 := by exact warp_of_value ε _ _ (repDistSq_line f i j) (repDistSq_line_pos f i j hf h)

private lemma repDistSq_onehot_warp_ne {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ)
    (i j : Fin n) (hf : f i 0 = f j 0 → i = j) (h : i ≠ j) :
    repDistSq (onehotRep f ε) i j = distWarp ε (repDistSq f i j) := by exact eq_of_both (repDistSq_onehot_ne f ε i j h) (line_warp_value f ε i j hf h)

private lemma repDistSq_onehot_warp_eq {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i j : Fin n) (h : i = j) :
    repDistSq (onehotRep f ε) i j = distWarp ε (repDistSq f i j) := by simp [repDistSq, distWarp, h]

private lemma eq_of_cases_eq {α : Type*} (i j : α) (a b : ℝ) (h1 : i = j → a = b) (h2 : i ≠ j → a = b) : a = b := by apply by_eq_or_ne <;> assumption

/-- The squared distances of `onehotRep f ε` are the warped squared distances of a one-dimensional
representation `f`, for every pair of inputs that `f` separates or that are equal. -/
theorem repDistSq_onehot_eq_warp {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ)
    (i j : Fin n) (hf : f i 0 = f j 0 → i = j) :
    repDistSq (onehotRep f ε) i j = distWarp ε (repDistSq f i j) := by exact eq_of_cases_eq i j _ _ (repDistSq_onehot_warp_eq f ε i j) (repDistSq_onehot_warp_ne f ε i j hf)

/-! ### The schedule has no ties -/

private lemma quad_mid_linear (N a b c : ℤ) (hN : 0 < N)
    (h : 2 * (a ^ 2 + N * a) = b ^ 2 + N * b + (c ^ 2 + N * c))
    (h1 : b ^ 2 + c ^ 2 - 2 * a ^ 2 < N) (h2 : -N < b ^ 2 + c ^ 2 - 2 * a ^ 2) :
    2 * a - b - c = 0 := by nlinarith [sq_nonneg (N + c), sq_nonneg (N - c), sq_nonneg (N + b), sq_nonneg (N - b), sq_nonneg (N + a), sq_nonneg (N - a)]

private lemma quad_mid_eq (N a b c : ℤ) (h0 : 2 * a - b - c = 0)
    (h : 2 * (a ^ 2 + N * a) = b ^ 2 + N * b + (c ^ 2 + N * c)) : b = c := by exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero (n := 2) (by linear_combination (b + c + 2 * a + 2 * N) * h0 - 2 * h))

private lemma square_bounds (n a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (han : a < n)
    (hbn : b < n) (hcn : c < n) :
    b ^ 2 + c ^ 2 - 2 * a ^ 2 < 2 * n ^ 2 ∧ -(2 * n ^ 2) < b ^ 2 + c ^ 2 - 2 * a ^ 2 := by
      refine ⟨?_, ?_⟩
      · nlinarith
      · nlinarith

private lemma two_sq_pos (n a : ℤ) (ha : 0 ≤ a) (han : a < n) : 0 < 2 * n ^ 2 := by nlinarith

private lemma quad_mid_zero (N a b c : ℤ) (hN : 0 < N)
    (h : 2 * (a ^ 2 + N * a) = b ^ 2 + N * b + (c ^ 2 + N * c))
    (hB : b ^ 2 + c ^ 2 - 2 * a ^ 2 < N ∧ -N < b ^ 2 + c ^ 2 - 2 * a ^ 2) : 2 * a - b - c = 0 := by exact quad_mid_linear N a b c hN h hB.1 hB.2

private lemma quad_mid_of (N a b c : ℤ) (hN : 0 < N)
    (h : 2 * (a ^ 2 + N * a) = b ^ 2 + N * b + (c ^ 2 + N * c))
    (hB : b ^ 2 + c ^ 2 - 2 * a ^ 2 < N ∧ -N < b ^ 2 + c ^ 2 - 2 * a ^ 2) : b = c := by exact quad_mid_eq N a b c (quad_mid_zero N a b c hN h hB) h

private lemma quad_mid (n a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (han : a < n)
    (hbn : b < n) (hcn : c < n)
    (h : 2 * (a ^ 2 + 2 * n ^ 2 * a) = b ^ 2 + 2 * n ^ 2 * b + (c ^ 2 + 2 * n ^ 2 * c)) :
    b = c := by exact quad_mid_of _ a b c (two_sq_pos n a ha han) h ⟨(square_bounds n a b c ha hb hc han hbn hcn).1, (square_bounds n a b c ha hb hc han hbn hcn).2⟩

private lemma fin_size_pos {n : ℕ} (i : Fin n) : 0 < n := by exact Fin.pos ‹_›

private lemma index_cast_ne {n : ℕ} (i : Fin n) : (n : ℝ) ≠ 0 := by
  simp_all
  linarith [fin_size_pos i]

private lemma fin_cast_nonneg {n : ℕ} (i : Fin n) : (0 : ℤ) ≤ (i : ℤ) := by exact by omega

private lemma fin_cast_lt {n : ℕ} (i : Fin n) : (i : ℤ) < (n : ℤ) := by exact by omega

private lemma schedule_ring (m a : ℝ) (hm : m ≠ 0) :
    2 * m ^ 2 * (a + a ^ 2 / (2 * m ^ 2)) = a ^ 2 + 2 * m ^ 2 * a := by field_simp; ring

private lemma schedule_scaled_real {n : ℕ} (i : Fin n) :
    2 * (n : ℝ) ^ 2 * scheduleRep n i 0 = (i : ℝ) ^ 2 + 2 * (n : ℝ) ^ 2 * (i : ℝ) := by
      apply schedule_ring
      intro h
      exact index_cast_ne ‹_› ‹_›

private lemma cast_quad (a n : ℕ) :
    (((a : ℤ) ^ 2 + 2 * (n : ℤ) ^ 2 * (a : ℤ) : ℤ) : ℝ) = (a : ℝ) ^ 2 + 2 * (n : ℝ) ^ 2 * (a : ℝ) := by norm_num

private lemma schedule_scaled {n : ℕ} (i : Fin n) :
    2 * (n : ℝ) ^ 2 * scheduleRep n i 0 =
      (((i : ℤ) ^ 2 + 2 * (n : ℤ) ^ 2 * (i : ℤ) : ℤ) : ℝ) := by exact eq_of_both (schedule_scaled_real i) (cast_quad _ n)

private lemma cast_eq_of_scaled (a b : ℤ) (c s t : ℝ) (ha : c * s = (a : ℝ)) (hb : c * t = (b : ℝ))
    (h : s = t) : (a : ℝ) = (b : ℝ) := by exact Eq.trans (Eq.trans (Eq.symm ha) (congrArg (fun x => c * x) h)) hb

private lemma int_eq_of_cast_eq (a b : ℤ) (h : (a : ℝ) = (b : ℝ)) : a = b := by exact Int.cast_injective ‹_›

private lemma int_eq_of_scaled (a b : ℤ) (c s t : ℝ) (ha : c * s = (a : ℝ)) (hb : c * t = (b : ℝ))
    (h : s = t) : a = b := by exact int_eq_of_cast_eq a b (cast_eq_of_scaled a b c s t ha hb h)

private lemma schedule_scaled_eq {n : ℕ} (i j : Fin n) (h : scheduleRep n i 0 = scheduleRep n j 0) :
    (i : ℤ) ^ 2 + 2 * (n : ℤ) ^ 2 * (i : ℤ) = (j : ℤ) ^ 2 + 2 * (n : ℤ) ^ 2 * (j : ℤ) := by exact int_eq_of_scaled _ _ _ _ _ (schedule_scaled i) (schedule_scaled j) h

private lemma two_sq_pos_fin {n : ℕ} (i : Fin n) : 0 < 2 * (n : ℤ) ^ 2 := by
  refine two_sq_pos ↑n 0 ?_ ?_
  · simp
  · linarith [fin_cast_nonneg i, fin_cast_lt i]

private lemma schedule_injective_val {n : ℕ} (i j : Fin n)
    (h : scheduleRep n i 0 = scheduleRep n j 0) : (i : ℤ) = (j : ℤ) := by nlinarith [schedule_scaled_eq i j h, two_sq_pos_fin j, fin_cast_nonneg j]

private lemma fin_eq_of_cast {n : ℕ} (i j : Fin n) (h : (i : ℤ) = (j : ℤ)) : i = j := by exact Fin.ext (by omega)

private lemma schedule_injective {n : ℕ} (i j : Fin n)
    (h : scheduleRep n i 0 = scheduleRep n j 0) : i = j := by exact fin_eq_of_cast i j (schedule_injective_val i j h)

private lemma sq_sub_eq_cases (a b c : ℝ) (h : (a - b) ^ 2 = (a - c) ^ 2) :
    b = c ∨ 2 * a = b + c := by
      simp only [pow_succ] at *
      grind

private lemma int_mid_of_scaled (a b c : ℤ) (k s t u : ℝ) (ha : k * s = (a : ℝ)) (hb : k * t = (b : ℝ))
    (hc : k * u = (c : ℝ)) (h : 2 * s = t + u) : ((2 * a : ℤ) : ℝ) = ((b + c : ℤ) : ℝ) := by grind

private lemma int_mid_eq (a b c : ℤ) (k s t u : ℝ) (ha : k * s = (a : ℝ)) (hb : k * t = (b : ℝ))
    (hc : k * u = (c : ℝ)) (h : 2 * s = t + u) : 2 * a = b + c := by exact Int.cast_inj.mp (int_mid_of_scaled a b c k s t u ha hb hc h)

private lemma schedule_mid_scaled {n : ℕ} (x y z : Fin n)
    (h : 2 * scheduleRep n x 0 = scheduleRep n y 0 + scheduleRep n z 0) :
    2 * ((x : ℤ) ^ 2 + 2 * (n : ℤ) ^ 2 * (x : ℤ)) =
      (y : ℤ) ^ 2 + 2 * (n : ℤ) ^ 2 * (y : ℤ) + ((z : ℤ) ^ 2 + 2 * (n : ℤ) ^ 2 * (z : ℤ)) := by exact int_mid_eq _ _ _ _ _ _ _ (schedule_scaled x) (schedule_scaled y) (schedule_scaled z) h

private lemma schedule_mid_val {n : ℕ} (x y z : Fin n)
    (h : 2 * scheduleRep n x 0 = scheduleRep n y 0 + scheduleRep n z 0) : (y : ℤ) = (z : ℤ) := by
  exact quad_mid _ _ _ _ (fin_cast_nonneg x) (fin_cast_nonneg y) (fin_cast_nonneg z) (fin_cast_lt x) (fin_cast_lt y) (fin_cast_lt z) (schedule_mid_scaled x y z h)

private lemma schedule_mid {n : ℕ} (x y z : Fin n)
    (h : 2 * scheduleRep n x 0 = scheduleRep n y 0 + scheduleRep n z 0) : y = z := by exact fin_eq_of_cast y z (schedule_mid_val x y z h)

private lemma eq_of_or {α : Type*} {P Q : Prop} {y z : α} (h : P ∨ Q) (hp : P → y = z) (hq : Q → y = z) : y = z := by apply Or.elim <;> assumption

private lemma eq_of_or_real {α : Type*} {y z : α} (a b c d : ℝ) (hp : a = b → y = z) (hq : c = d → y = z)
    (h : a = b ∨ c = d) : y = z := by exact eq_of_or h hp hq

private lemma eq_of_or_mid {n : ℕ} (x y z : Fin n)
    (h : scheduleRep n y 0 = scheduleRep n z 0 ∨
      2 * scheduleRep n x 0 = scheduleRep n y 0 + scheduleRep n z 0) : y = z := by exact eq_of_or_real _ _ _ _ (schedule_injective y z) (schedule_mid x y z) h

private lemma line_sq_eq {n : ℕ} (f : Rep (Fin n) 1) (x y z : Fin n) (h : repDistSq f x y = repDistSq f x z) :
    (f x 0 - f y 0) ^ 2 = (f x 0 - f z 0) ^ 2 := by
      rw [← repDistSq_line]
      aesop (add safe repDistSq_line)

/-- From every point of the schedule, distinct points have distinct distances. -/
theorem scheduleRep_no_ties {n : ℕ} (x y z : Fin n)
    (h : repDistSq (scheduleRep n) x y = repDistSq (scheduleRep n) x z) : y = z := by exact eq_of_or_mid x y z (sq_sub_eq_cases (scheduleRep n x 0) (scheduleRep n y 0) (scheduleRep n z 0) (line_sq_eq (scheduleRep n) x y z h))

private lemma card_univ_erase {n : ℕ} (x : Fin n) :
    ((Finset.univ : Finset (Fin n)).erase x).card = n - 1 := by simp [Finset.card_erase_of_mem]

private lemma le_card_univ_erase {n k : ℕ} (x : Fin n) (hk : k ≤ n - 1) :
    k ≤ ((Finset.univ : Finset (Fin n)).erase x).card := by
      (
        have h1 := card_univ_erase x
        omega
      )

/-- Every neighborhood of the schedule with `k ≤ n - 1` has exactly `k` points. -/
theorem scheduleRep_knnSet_card {n : ℕ} (k : ℕ) (hk : k ≤ n - 1) (x : Fin n) :
    (knnSet k Finset.univ (repDistSq (scheduleRep n)) x).card = k := by exact knnSet_card_of_no_ties k _ _ x (le_card_univ_erase x hk) fun y a y' a1 => scheduleRep_no_ties x y y'

private lemma schedule_warp {n : ℕ} (ε : ℝ) : ∀ x y : Fin n,
    repDistSq (onehotRep (scheduleRep n) ε) x y = distWarp ε (repDistSq (scheduleRep n) x y) := by
      (
        intro x y
        exact repDistSq_onehot_eq_warp _ ε x y (schedule_injective x y)
      )

/-- **Complete local agreement.** The schedule and its high-dimensional copy have mutual-kNN
overlap `1` at each query point whenever `0 < k` and `k ≤ n - 1`. -/
theorem schedule_mutualKnn_eq_one {n : ℕ} (ε : ℝ) (hε : 0 < ε) (k : ℕ) (hk : 0 < k)
    (hkn : k ≤ n - 1) (x : Fin n) :
    mutualKnn k (knnSet k Finset.univ (repDistSq (scheduleRep n)) x)
      (knnSet k Finset.univ (repDistSq (onehotRep (scheduleRep n) ε)) x) = 1 := by exact mutualKnn_warp_eq_one k hk _ _ _ _ (distWarp_strictMono ε hε) (schedule_warp ε) x (scheduleRep_knnSet_card k hkn x)

/-! ### Linear CKA of the schedule and its copy -/

/-- Centered coordinate of a one-dimensional representation. For `n = 0` there is no index `i`, so the
convention for division by zero plays no role. -/
noncomputable def centeredCoord {n : ℕ} (f : Rep (Fin n) 1) (i : Fin n) : ℝ :=
  f i 0 - (∑ l, f l 0) / n

/-- Sum of the squared centered coordinates. -/
noncomputable def spread {n : ℕ} (f : Rep (Fin n) 1) : ℝ := ∑ i, centeredCoord f i ^ 2

/-- Entry of the centering matrix `1 - (1/n) 11ᵀ`. For `n = 0` there are no indices, so the convention
for division by zero plays no role. -/
noncomputable def centeringEntry (n : ℕ) (i j : Fin n) : ℝ := (if i = j then 1 else 0) - 1 / (n : ℝ)

private lemma gram_line_apply {n : ℕ} (f : Rep (Fin n) 1) (i j : Fin n) :
    gramMatrixFin f i j = f i 0 * f j 0 := by exact dot_fin_one _ _

private lemma sum_mul_left_fin {n : ℕ} (c : ℝ) (a : Fin n → ℝ) : ∑ l, c * a l = c * ∑ l, a l := by
  have key : ∑ l : Fin n, (c * a l + -1 * (c * a l)) = (0 : ℝ) := Finset.sum_eq_zero fun l _ => by ring
  have key_sum : ∑ l : Fin n, (c * a l + -1 * (c * a l)) = c * ∑ l : Fin n, a l + -1 * ∑ l : Fin n, c * a l := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)
  linear_combination key_sum - key

private lemma sum_mul_right_fin {n : ℕ} (c : ℝ) (a : Fin n → ℝ) : ∑ l, a l * c = (∑ l, a l) * c := by
  have key : ∑ l : Fin n, (c * a l + -1 * (a l * c)) = (0 : ℝ) := Finset.sum_eq_zero fun l _ => by ring
  have key_sum : ∑ l : Fin n, (c * a l + -1 * (a l * c)) = c * ∑ l : Fin n, a l + -1 * ∑ l : Fin n, a l * c := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)
  linear_combination key_sum - key

private lemma sum_sum_mul {n : ℕ} (a : Fin n → ℝ) : ∑ k, ∑ l, a k * a l = (∑ k, a k) ^ 2 := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

private lemma rank_one_center_ring (p q A m : ℝ) :
    p * q - p * A / m - A * q / m + A ^ 2 / m ^ 2 = (p - A / m) * (q - A / m) := by field_simp; ring

private lemma center_entry_of {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (k r c t : ℝ) (hk : K i j = k)
    (hr : ∑ l, K i l = r) (hc : ∑ l, K l j = c) (ht : ∑ u, ∑ l, K u l = t) :
    centerMatrix K i j = k - r / n - c / n + t / (n : ℝ) ^ 2 := by simp [centerMatrix, hk, hr, hc, ht]

private lemma gram_line_row {n : ℕ} (f : Rep (Fin n) 1) (i : Fin n) :
    ∑ l, gramMatrixFin f i l = f i 0 * ∑ l, f l 0 := by simp only [gram_line_apply, sum_mul_left_fin]

private lemma gram_line_col {n : ℕ} (f : Rep (Fin n) 1) (j : Fin n) :
    ∑ l, gramMatrixFin f l j = (∑ l, f l 0) * f j 0 := by simp only [gram_line_apply, sum_mul_right_fin]

private lemma gram_line_total {n : ℕ} (f : Rep (Fin n) 1) :
    ∑ u, ∑ l, gramMatrixFin f u l = (∑ l, f l 0) ^ 2 := by
      simp only [gram_line_apply]
      apply sum_sum_mul

private lemma center_line_formula {n : ℕ} (f : Rep (Fin n) 1) (i j : Fin n) :
    centerMatrix (gramMatrixFin f) i j = f i 0 * f j 0 - f i 0 * (∑ l, f l 0) / n -
      (∑ l, f l 0) * f j 0 / n + (∑ l, f l 0) ^ 2 / (n : ℝ) ^ 2 := by exact center_entry_of _ i j _ _ _ _ (gram_line_apply f i j) (gram_line_row f i) (gram_line_col f j) (gram_line_total f)

private lemma center_gram_line {n : ℕ} (f : Rep (Fin n) 1) (i j : Fin n) :
    centerMatrix (gramMatrixFin f) i j = centeredCoord f i * centeredCoord f j := by exact Eq.trans (center_line_formula f i j) (rank_one_center_ring _ _ _ _)

private lemma gram_onehot_apply {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i j : Fin n) :
    gramMatrixFin (onehotRep f ε) i j = (if i = j then 1 else 0) + ε ^ 2 * (f i 0 * f j 0) := by
  exact onehot_dot f ε _ _

private lemma sum_indicator_row {n : ℕ} (i : Fin n) : ∑ l, (if i = l then (1 : ℝ) else 0) = 1 := by
  simp [Finset.sum_ite_eq]

private lemma sum_indicator_col {n : ℕ} (j : Fin n) : ∑ k, (if k = j then (1 : ℝ) else 0) = 1 := by
  simp [Finset.sum_ite_eq']

private lemma onehot_row_sum {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i : Fin n) :
    ∑ l, gramMatrixFin (onehotRep f ε) i l = 1 + ε ^ 2 * (f i 0 * ∑ l, f l 0) := by simp only [gram_onehot_apply, Finset.sum_add_distrib, sum_indicator_row, sum_mul_left_fin]

private lemma onehot_col_sum {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (j : Fin n) :
    ∑ k, gramMatrixFin (onehotRep f ε) k j = 1 + ε ^ 2 * ((∑ l, f l 0) * f j 0) := by simp only [gram_onehot_apply, Finset.sum_add_distrib, sum_indicator_col, sum_mul_left_fin, sum_mul_right_fin]

private lemma sum_one_add_mul {n : ℕ} (e A : ℝ) (a : Fin n → ℝ) :
    ∑ k, (1 + e * (a k * A)) = n + e * ((∑ k, a k) * A) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, Finset.card_univ, Fintype.card_fin]
      ring

private lemma onehot_total {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) :
    ∑ k, ∑ l, gramMatrixFin (onehotRep f ε) k l = n + ε ^ 2 * ((∑ l, f l 0) * ∑ l, f l 0) := by simp only [onehot_row_sum, sum_one_add_mul]

private lemma onehot_center_ring (t e p q A m : ℝ) (hm : m ≠ 0) :
    t + e * (p * q) - (1 + e * (p * A)) / m - (1 + e * (A * q)) / m + (m + e * (A * A)) / m ^ 2 =
      t - 1 / m + e * ((p - A / m) * (q - A / m)) := by field_simp; ring

private lemma center_onehot_formula {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i j : Fin n) :
    centerMatrix (gramMatrixFin (onehotRep f ε)) i j =
      (if i = j then 1 else 0) + ε ^ 2 * (f i 0 * f j 0) - (1 + ε ^ 2 * (f i 0 * ∑ l, f l 0)) / n -
        (1 + ε ^ 2 * ((∑ l, f l 0) * f j 0)) / n +
        (n + ε ^ 2 * ((∑ l, f l 0) * ∑ l, f l 0)) / (n : ℝ) ^ 2 := by exact center_entry_of _ i j _ _ _ _ (gram_onehot_apply f ε i j) (onehot_row_sum f ε i) (onehot_col_sum f ε j) (onehot_total f ε)

private lemma center_onehot_value {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i j : Fin n) :
    (if i = j then 1 else 0) + ε ^ 2 * (f i 0 * f j 0) - (1 + ε ^ 2 * (f i 0 * ∑ l, f l 0)) / n -
        (1 + ε ^ 2 * ((∑ l, f l 0) * f j 0)) / n +
        (n + ε ^ 2 * ((∑ l, f l 0) * ∑ l, f l 0)) / (n : ℝ) ^ 2 =
      centeringEntry n i j + ε ^ 2 * (centeredCoord f i * centeredCoord f j) := by
        apply onehot_center_ring
        intro h
        exact index_cast_ne ‹_› ‹_›

private lemma center_gram_onehot {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (i j : Fin n) :
    centerMatrix (gramMatrixFin (onehotRep f ε)) i j =
      centeringEntry n i j + ε ^ 2 * (centeredCoord f i * centeredCoord f j) := by exact Eq.trans (center_onehot_formula f ε i j) (center_onehot_value f ε i j)

private lemma sum_const_real (n : ℕ) (c : ℝ) : ∑ _i : Fin n, c = n * c := by
  have key : ∑ i : Fin n, (-1 * c + c) = (0 : ℝ) := Finset.sum_eq_zero fun i _ => by ring
  have key_sum : ∑ i : Fin n, (-1 * c + c) = -1 * ∑ _i : Fin n, c + (↑n : ℝ) * c := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (by simp))
  linear_combination key_sum - key

private lemma sum_centered_eq {n : ℕ} (f : Rep (Fin n) 1) :
    ∑ i, centeredCoord f i = ∑ i, f i 0 - n * ((∑ l, f l 0) / n) := by simp only [centeredCoord, Finset.sum_sub_distrib, sum_const_real]

private lemma mul_div_self_cancel (m A : ℝ) (hm : m ≠ 0) : A - m * (A / m) = 0 := by field_simp; ring

private lemma sum_centered_zero {n : ℕ} (hn : (n : ℝ) ≠ 0) (f : Rep (Fin n) 1) :
    ∑ i, centeredCoord f i = 0 := by
      rw [sum_centered_eq]
      apply mul_div_self_cancel; assumption

private lemma quartic_sum {n : ℕ} (v : Fin n → ℝ) :
    ∑ i, ∑ j, v i * v j * (v i * v j) = (∑ i, v i ^ 2) ^ 2 := by
      rw [show ∑ i : Fin n, ∑ j : Fin n, v i * v j * (v i * v j) = (∑ j : Fin n, v j ^ 2) * ∑ i : Fin n, v i ^ 2 from (Finset.sum_congr rfl fun i _ => show ∑ j : Fin n, v i * v j * (v i * v j) = (∑ j : Fin n, v j ^ 2) * v i ^ 2 from by rw [show ∑ j : Fin n, v i * v j * (v i * v j) = v i ^ 2 * ∑ j : Fin n, v j ^ 2 from (Finset.sum_congr rfl fun j _ => show v i * v j * (v i * v j) = v i ^ 2 * v j ^ 2 from by ring).trans (Finset.mul_sum _ _ _).symm]; ring).trans (Finset.mul_sum _ _ _).symm]
      ring

private lemma indicator_quadratic {n : ℕ} (v : Fin n → ℝ) :
    ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * (v i * v j) = ∑ i, v i ^ 2 := by simp [pow_two]

private lemma centering_split {n : ℕ} (v : Fin n → ℝ) :
    ∑ i, ∑ j, centeringEntry n i j * (v i * v j) =
      ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * (v i * v j) - 1 / n * ∑ i, ∑ j, v i * v j := by simp only [centeringEntry, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

private lemma sum_sum_zero {n : ℕ} (v : Fin n → ℝ) (hv : ∑ i, v i = 0) : ∑ i, ∑ j, v i * v j = 0 := by
  (
    have h1 := sum_sum_mul v
    nlinarith
  )

private lemma sub_mul_zero {a b c d : ℝ} (h : a = b - c * d) (hd : d = 0) : a = b := by exact Eq.trans (Eq.trans h (congrArg (fun x => b - x) (Eq.symm (congrArg (fun x => c * x) (Eq.symm hd))))) (show b - c * 0 = b from by ring)

private lemma sub_mul_zero_trans {a b c d s : ℝ} (h : a = b - c * d) (hd : d = 0) (hb : b = s) : a = s := by exact Eq.trans (sub_mul_zero h hd) hb

private lemma centering_quadratic {n : ℕ} (v : Fin n → ℝ) (hv : ∑ i, v i = 0) :
    ∑ i, ∑ j, centeringEntry n i j * (v i * v j) = ∑ i, v i ^ 2 := by exact sub_mul_zero_trans (centering_split v) (sum_sum_zero v hv) (indicator_quadratic v)

private lemma indicator_sq_ring (m t : ℝ) (ht : t * t = t) :
    (t - 1 / m) * (t - 1 / m) = (1 - 2 / m) * t + 1 / m ^ 2 := by linear_combination ht

private lemma indicator_idem (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) * (if P then (1 : ℝ) else 0) = if P then 1 else 0 := by grind

private lemma centering_sq_entry (n : ℕ) (i j : Fin n) :
    centeringEntry n i j * centeringEntry n i j =
      (1 - 2 / n) * (if i = j then 1 else 0) + 1 / (n : ℝ) ^ 2 := by exact indicator_sq_ring _ _ (indicator_idem _)

private lemma sum_affine_indicator {n : ℕ} (a c : ℝ) (i : Fin n) :
    ∑ j, (a * (if i = j then 1 else 0) + c) = a + n * c := by simp [Finset.sum_add_distrib]

private lemma sum_eq_of_forall {n : ℕ} (u v : Fin n → ℝ) (h : ∀ i, u i = v i) : ∑ i, u i = ∑ i, v i := by exact Finset.sum_congr rfl fun x a => h x

private lemma centering_sq_row (n : ℕ) (i : Fin n) :
    ∑ j, centeringEntry n i j * centeringEntry n i j = 1 - 2 / n + n * (1 / (n : ℝ) ^ 2) := by simp only [PlatonicRep.ViewTopology.centering_sq_entry, PlatonicRep.ViewTopology.sum_affine_indicator, Eq.trans]

private lemma centering_sq_value (m : ℝ) (hm : m ≠ 0) :
    m * (1 - 2 / m + m * (1 / m ^ 2)) = m - 1 := by field_simp; ring

private lemma sum_of_const {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (h : ∀ i, u i = c) : ∑ i, u i = n * c := by
  (
    have h1 := sum_const_real n c
    have h2 := sum_eq_of_forall u _ h
    linarith
  )

private lemma sum_const_trans {n : ℕ} (u : Fin n → ℝ) (c s : ℝ) (h : ∀ i, u i = c) (hs : n * c = s) :
    ∑ i, u i = s := by exact Eq.trans (sum_of_const u c h) hs

private lemma centering_sq_total {n : ℕ} (hn : (n : ℝ) ≠ 0) :
    ∑ i, ∑ j, centeringEntry n i j * centeringEntry n i j = n - 1 := by exact sum_const_trans _ _ _ (centering_sq_row n) (centering_sq_value _ hn)

private lemma frob_of_entries {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → Fin n → ℝ)
    (hA : ∀ i j, A i j = a i j) (hB : ∀ i j, B i j = b i j) :
    frobInner A B = ∑ i, ∑ j, a i j * b i j := by simp [frobInner, hA, hB]

private lemma quartic_spread {n : ℕ} (f : Rep (Fin n) 1) :
    ∑ i, ∑ j, centeredCoord f i * centeredCoord f j * (centeredCoord f i * centeredCoord f j) =
      spread f ^ 2 := by exact quartic_sum _

private lemma centering_spread {n : ℕ} (hn : (n : ℝ) ≠ 0) (f : Rep (Fin n) 1) :
    ∑ i, ∑ j, centeringEntry n i j * (centeredCoord f i * centeredCoord f j) = spread f := by exact centering_quadratic _ (sum_centered_zero hn f)

private lemma frob_line_line {n : ℕ} (f : Rep (Fin n) 1) :
    frobInner (centerMatrix (gramMatrixFin f)) (centerMatrix (gramMatrixFin f)) = spread f ^ 2 := by
  simp only [PlatonicRep.ViewTopology.frob_of_entries, PlatonicRep.ViewTopology.center_gram_line, PlatonicRep.ViewTopology.quartic_spread, Eq.trans]

private lemma sum_cross {n : ℕ} (e : ℝ) (h p : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, p i j * (h i j + e * p i j) =
      ∑ i, ∑ j, h i j * p i j + e * ∑ i, ∑ j, p i j * p i j := by
        have key : ∑ i : Fin n, (∑ j : Fin n, h i j * p i j + (e * ∑ j : Fin n, p i j * p i j + -1 * ∑ j : Fin n, p i j * (h i j + e * p i j))) = (0 : ℝ) := Finset.sum_eq_zero fun i _ => by have key : ∑ j : Fin n, (-1 * (h i j * p i j) + (-e * (p i j * p i j) + p i j * (h i j + e * p i j))) = (0 : ℝ) := Finset.sum_eq_zero (fun j _ => by ring); have key_sum : ∑ j : Fin n, (-1 * (h i j * p i j) + (-e * (p i j * p i j) + p i j * (h i j + e * p i j))) = -1 * ∑ j : Fin n, h i j * p i j + (-e * ∑ j : Fin n, p i j * p i j + ∑ j : Fin n, p i j * (h i j + e * p i j)) := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm rfl))); linear_combination key_sum - key
        have key_sum : ∑ i : Fin n, (∑ j : Fin n, h i j * p i j + (e * ∑ j : Fin n, p i j * p i j + -1 * ∑ j : Fin n, p i j * (h i j + e * p i j))) = ∑ i : Fin n, ∑ j : Fin n, h i j * p i j + (e * ∑ i : Fin n, ∑ j : Fin n, p i j * p i j + -1 * ∑ i : Fin n, ∑ j : Fin n, p i j * (h i j + e * p i j)) := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)))
        linear_combination key_sum - key

private lemma add_mul_values {a b c e s t : ℝ} (h : a = b + e * c) (hb : b = s) (hc : c = t) : a = s + e * t := by exact Eq.trans (Eq.trans h (congrArg (fun x => x + e * c) hb)) (congrArg (fun x => s + x) (congrArg (fun x => e * x) hc))

private lemma sum_cross_spread {n : ℕ} (f : Rep (Fin n) 1) (e : ℝ) :
    ∑ i, ∑ j, centeredCoord f i * centeredCoord f j *
        (centeringEntry n i j + e * (centeredCoord f i * centeredCoord f j)) =
      ∑ i, ∑ j, centeringEntry n i j * (centeredCoord f i * centeredCoord f j) +
        e * ∑ i, ∑ j, centeredCoord f i * centeredCoord f j * (centeredCoord f i * centeredCoord f j) := by exact sum_cross e _ _

private lemma cross_spread {n : ℕ} (hn : (n : ℝ) ≠ 0) (f : Rep (Fin n) 1) (e : ℝ) :
    ∑ i, ∑ j, centeredCoord f i * centeredCoord f j *
        (centeringEntry n i j + e * (centeredCoord f i * centeredCoord f j)) =
      spread f + e * spread f ^ 2 := by exact add_mul_values (sum_cross_spread f e) (centering_spread hn f) (quartic_spread f)

private lemma frob_line_onehot_sum {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) :
    frobInner (centerMatrix (gramMatrixFin f)) (centerMatrix (gramMatrixFin (onehotRep f ε))) =
      ∑ i, ∑ j, centeredCoord f i * centeredCoord f j *
        (centeringEntry n i j + ε ^ 2 * (centeredCoord f i * centeredCoord f j)) := by exact frob_of_entries _ _ _ _ (center_gram_line f) (center_gram_onehot f ε)

private lemma frob_line_onehot {n : ℕ} (hn : (n : ℝ) ≠ 0) (f : Rep (Fin n) 1) (ε : ℝ) :
    frobInner (centerMatrix (gramMatrixFin f)) (centerMatrix (gramMatrixFin (onehotRep f ε))) =
      spread f + ε ^ 2 * spread f ^ 2 := by exact Eq.trans (frob_line_onehot_sum f ε) (cross_spread hn f _)

private lemma sum_square {n : ℕ} (e : ℝ) (h p : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, (h i j + e * p i j) * (h i j + e * p i j) =
      ∑ i, ∑ j, h i j * h i j + 2 * e * ∑ i, ∑ j, h i j * p i j +
        e ^ 2 * ∑ i, ∑ j, p i j * p i j := by
          have key : ∑ i : Fin n, (∑ j : Fin n, h i j * h i j + (2 * e * ∑ j : Fin n, h i j * p i j + (e ^ 2 * ∑ j : Fin n, p i j * p i j + -1 * ∑ j : Fin n, (h i j + e * p i j) * (h i j + e * p i j)))) = (0 : ℝ) := Finset.sum_eq_zero fun i _ => by have key : ∑ j : Fin n, (-1 * (h i j * h i j) + (-(2 * e) * (h i j * p i j) + (-e ^ 2 * (p i j * p i j) + (h i j + e * p i j) * (h i j + e * p i j)))) = (0 : ℝ) := Finset.sum_eq_zero (fun j _ => by ring); have key_sum : ∑ j : Fin n, (-1 * (h i j * h i j) + (-(2 * e) * (h i j * p i j) + (-e ^ 2 * (p i j * p i j) + (h i j + e * p i j) * (h i j + e * p i j)))) = -1 * ∑ j : Fin n, h i j * h i j + (-(2 * e) * ∑ j : Fin n, h i j * p i j + (-e ^ 2 * ∑ j : Fin n, p i j * p i j + ∑ j : Fin n, (h i j + e * p i j) * (h i j + e * p i j))) := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm rfl))))); linear_combination key_sum - key
          have key_sum : ∑ i : Fin n, (∑ j : Fin n, h i j * h i j + (2 * e * ∑ j : Fin n, h i j * p i j + (e ^ 2 * ∑ j : Fin n, p i j * p i j + -1 * ∑ j : Fin n, (h i j + e * p i j) * (h i j + e * p i j)))) = ∑ i : Fin n, ∑ j : Fin n, h i j * h i j + (2 * e * ∑ i : Fin n, ∑ j : Fin n, h i j * p i j + (e ^ 2 * ∑ i : Fin n, ∑ j : Fin n, p i j * p i j + -1 * ∑ i : Fin n, ∑ j : Fin n, (h i j + e * p i j) * (h i j + e * p i j))) := Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm)))))
          linear_combination key_sum - key

private lemma add_three_values {a b c d e s t u : ℝ} (h : a = b + 2 * e * c + e ^ 2 * d) (hb : b = s)
    (hc : c = t) (hd : d = u) : a = s + 2 * e * t + e ^ 2 * u := by exact Eq.trans (Eq.trans (Eq.trans h (congrArg (fun x => b + 2 * e * c + x) (congrArg (fun x => e ^ 2 * x) hd))) (congrArg (fun x => x + e ^ 2 * u) (congrArg (fun x => b + x) (congrArg (fun x => 2 * e * x) hc)))) (congrArg (fun x => x + e ^ 2 * u) (congrArg (fun x => x + 2 * e * t) hb))

private lemma sum_square_spread {n : ℕ} (f : Rep (Fin n) 1) (e : ℝ) :
    ∑ i, ∑ j, (centeringEntry n i j + e * (centeredCoord f i * centeredCoord f j)) *
        (centeringEntry n i j + e * (centeredCoord f i * centeredCoord f j)) =
      ∑ i, ∑ j, centeringEntry n i j * centeringEntry n i j +
        2 * e * ∑ i, ∑ j, centeringEntry n i j * (centeredCoord f i * centeredCoord f j) +
        e ^ 2 * ∑ i, ∑ j, centeredCoord f i * centeredCoord f j * (centeredCoord f i * centeredCoord f j) := by exact sum_square e _ _

private lemma square_spread {n : ℕ} (hn : (n : ℝ) ≠ 0) (f : Rep (Fin n) 1) (e : ℝ) :
    ∑ i, ∑ j, (centeringEntry n i j + e * (centeredCoord f i * centeredCoord f j)) *
        (centeringEntry n i j + e * (centeredCoord f i * centeredCoord f j)) =
      n - 1 + 2 * e * spread f + e ^ 2 * spread f ^ 2 := by exact add_three_values (sum_square_spread f e) (centering_sq_total hn) (centering_spread hn f) (quartic_spread f)

private lemma frob_onehot_onehot_sum {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) :
    frobInner (centerMatrix (gramMatrixFin (onehotRep f ε)))
        (centerMatrix (gramMatrixFin (onehotRep f ε))) =
      ∑ i, ∑ j, (centeringEntry n i j + ε ^ 2 * (centeredCoord f i * centeredCoord f j)) *
        (centeringEntry n i j + ε ^ 2 * (centeredCoord f i * centeredCoord f j)) := by exact frob_of_entries _ _ _ _ (center_gram_onehot f ε) (center_gram_onehot f ε)

private lemma frob_onehot_onehot {n : ℕ} (hn : (n : ℝ) ≠ 0) (f : Rep (Fin n) 1) (ε : ℝ) :
    frobInner (centerMatrix (gramMatrixFin (onehotRep f ε)))
        (centerMatrix (gramMatrixFin (onehotRep f ε))) =
      n - 1 + 2 * ε ^ 2 * spread f + (ε ^ 2) ^ 2 * spread f ^ 2 := by exact Eq.trans (frob_onehot_onehot_sum f ε) (square_spread hn f _)

private lemma sqrt_sq_mul_of_pos (S D : ℝ) (hS : 0 < S) : √(S ^ 2 * D) = S * √D := by
  rw [Real.sqrt_mul]
  · rw [Real.sqrt_sq]; positivity
  · positivity

private lemma cancel_factor (S e r : ℝ) (hS : 0 < S) : (S + e * S ^ 2) / (S * r) = (1 + e * S) / r := by field_simp

private lemma cka_value_ring (S e D : ℝ) (hS : 0 < S) :
    (S + e * S ^ 2) / √(S ^ 2 * D) = (1 + e * S) / √D := by
      rw [sqrt_sq_mul_of_pos]
      · apply cancel_factor; assumption
      · linarith [sqrt_sq_mul_of_pos S D hS, cancel_factor S D D hS]

private lemma cka_of_values {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) (a b c : ℝ)
    (h1 : frobInner (centerMatrix K) (centerMatrix L) = a)
    (h2 : frobInner (centerMatrix K) (centerMatrix K) = b)
    (h3 : frobInner (centerMatrix L) (centerMatrix L) = c) : cka K L = a / √(b * c) := by simp [cka, h1, h2, h3]

private lemma cast_ne_of_pos {n : ℕ} (hn : 0 < n) : (n : ℝ) ≠ 0 := by
  intro h
  simp_all

private lemma cka_onehot_formula {n : ℕ} (hn : (n : ℝ) ≠ 0) (f : Rep (Fin n) 1) (ε : ℝ) :
    cka (gramMatrixFin f) (gramMatrixFin (onehotRep f ε)) =
      (spread f + ε ^ 2 * spread f ^ 2) /
        √(spread f ^ 2 * (n - 1 + 2 * ε ^ 2 * spread f + (ε ^ 2) ^ 2 * spread f ^ 2)) := by exact cka_of_values _ _ _ _ _ (frob_line_onehot hn f ε) (frob_line_line f) (frob_onehot_onehot hn f ε)

private lemma cka_onehot_cancel {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (hS : 0 < spread f) :
    (spread f + ε ^ 2 * spread f ^ 2) /
        √(spread f ^ 2 * (n - 1 + 2 * ε ^ 2 * spread f + (ε ^ 2) ^ 2 * spread f ^ 2)) =
      (1 + ε ^ 2 * spread f) / √(n - 1 + 2 * ε ^ 2 * spread f + (ε ^ 2) ^ 2 * spread f ^ 2) := by exact cka_value_ring _ _ _ hS

private lemma eq_trans_real {a b c : ℝ} (h1 : a = b) (h2 : b = c) : a = c := by exact Eq.trans ‹_› ‹_›

/-- **Closed form.** Linear CKA between a one-dimensional representation with positive spread
`S = ∑ᵢ (f(i) - mean)²` and its copy `onehotRep f ε`. -/
theorem cka_onehot_eq {n : ℕ} (hn : 0 < n) (f : Rep (Fin n) 1) (ε : ℝ) (hS : 0 < spread f) :
    cka (gramMatrixFin f) (gramMatrixFin (onehotRep f ε)) =
      (1 + ε ^ 2 * spread f) /
        √(n - 1 + 2 * ε ^ 2 * spread f + (ε ^ 2) ^ 2 * spread f ^ 2) := by exact eq_trans_real (cka_onehot_formula (cast_ne_of_pos hn) f ε) (cka_onehot_cancel f ε hS)

private lemma ratio_den_le (m e S : ℝ) (h0 : 0 ≤ e * S) : m ≤ m + 2 * e * S + e ^ 2 * S ^ 2 := by
  have key0 : (0 : ℝ) ≤ e * S := le_of_eq_of_le (by ring1) (le_of_le_of_eq h0 (by ring1))
  have goal' : m ≤ m + (2 : ℝ) * e * S + e ^ 2 * S ^ 2 := by linarith only [key0, show (0 : ℝ) ≤ e ^ 2 * S ^ 2 by positivity]
  exact le_of_eq_of_le (by ring1) (le_of_le_of_eq goal' (by ring1))

private lemma div_bound (a b r s : ℝ) (ha : a ≤ b) (hb : 0 ≤ b) (hr : 0 < r) (hrs : r ≤ s) : a / s ≤ b / r := by exact div_le_div₀ hb ha hr hrs

private lemma one_add_le_two (t : ℝ) (h : t ≤ 1) : 1 + t ≤ 2 := by exact by linarith

private lemma ratio_bound (m e S : ℝ) (hm : 0 < m) (h0 : 0 ≤ e * S) (h1 : e * S ≤ 1) :
    (1 + e * S) / √(m + 2 * e * S + e ^ 2 * S ^ 2) ≤ 2 / √m := by exact div_bound (1 + e * S) 2 √m √(m + 2 * e * S + e ^ 2 * S ^ 2) (one_add_le_two (e * S) h1) zero_le_two (Real.sqrt_pos_of_pos hm) (Real.sqrt_le_sqrt (ratio_den_le m e S h0))

private lemma ratio_pos' (m e S : ℝ) (hm : 0 < m) (h0 : 0 ≤ e * S) :
    0 < (1 + e * S) / √(m + 2 * e * S + e ^ 2 * S ^ 2) := by
      apply _root_.div_pos
      · linarith [div_pos hm hm]
      · rw [Real.sqrt_pos]
        nlinarith [div_pos hm hm]

private lemma pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < n := by exact by omega

private lemma one_lt_cast_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) < n := by exact Nat.one_lt_cast.2 (by omega)

private lemma cast_pred_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < n - 1 := by linarith [one_lt_cast_of_two_le hn]

private lemma scaled_spread_nonneg {n : ℕ} (f : Rep (Fin n) 1) (ε : ℝ) (hS : 0 < spread f) :
    0 ≤ ε ^ 2 * spread f := by
      (
        unfold spread
        positivity
      )

private lemma cka_ratio_pos {n : ℕ} (hn : 2 ≤ n) (f : Rep (Fin n) 1) (ε : ℝ) (hS : 0 < spread f) :
    0 < (1 + ε ^ 2 * spread f) / √(n - 1 + 2 * ε ^ 2 * spread f + (ε ^ 2) ^ 2 * spread f ^ 2) := by exact ratio_pos' _ _ _ (cast_pred_pos hn) (scaled_spread_nonneg f ε hS)

private lemma cka_ratio_le {n : ℕ} (hn : 2 ≤ n) (f : Rep (Fin n) 1) (ε : ℝ) (hS : 0 < spread f)
    (hε : ε ^ 2 * spread f ≤ 1) :
    (1 + ε ^ 2 * spread f) / √(n - 1 + 2 * ε ^ 2 * spread f + (ε ^ 2) ^ 2 * spread f ^ 2) ≤
      2 / √((n : ℝ) - 1) := by exact ratio_bound _ _ _ (cast_pred_pos hn) (scaled_spread_nonneg f ε hS) hε

private lemma cka_onehot_pos {n : ℕ} (hn : 2 ≤ n) (f : Rep (Fin n) 1) (ε : ℝ) (hS : 0 < spread f) :
    0 < cka (gramMatrixFin f) (gramMatrixFin (onehotRep f ε)) := by exact pos_of_value (cka_onehot_eq (by omega) f ε hS) (cka_ratio_pos hn f ε hS)

private lemma cka_onehot_bound {n : ℕ} (hn : 2 ≤ n) (f : Rep (Fin n) 1) (ε : ℝ) (hS : 0 < spread f)
    (hε : ε ^ 2 * spread f ≤ 1) :
    cka (gramMatrixFin f) (gramMatrixFin (onehotRep f ε)) ≤ 2 / √((n : ℝ) - 1) := by exact le_of_value (cka_onehot_eq (pos_of_two_le hn) f ε hS) (cka_ratio_le hn f ε hS hε)

/-- For small `ε` the CKA of the two representations is positive and at most `2 / √(n - 1)`. -/
theorem cka_onehot_le {n : ℕ} (hn : 2 ≤ n) (f : Rep (Fin n) 1) (ε : ℝ) (hS : 0 < spread f)
    (hε : ε ^ 2 * spread f ≤ 1) :
    0 < cka (gramMatrixFin f) (gramMatrixFin (onehotRep f ε)) ∧
      cka (gramMatrixFin f) (gramMatrixFin (onehotRep f ε)) ≤ 2 / √((n : ℝ) - 1) := by exact ⟨cka_onehot_pos hn f ε hS, cka_onehot_bound hn f ε hS hε⟩

private lemma spread_nonneg {n : ℕ} (f : Rep (Fin n) 1) : 0 ≤ spread f := by exact Finset.sum_nonneg fun i a => sq_nonneg _

private lemma centered_zero_of_spread {n : ℕ} (f : Rep (Fin n) 1) (h : spread f = 0) (i : Fin n) :
    centeredCoord f i = 0 := by simp_all [spread, sq_nonneg, Finset.sum_eq_zero_iff_of_nonneg]

private lemma value_eq_mean {n : ℕ} (f : Rep (Fin n) 1) (h : spread f = 0) (i : Fin n) :
    f i 0 = (∑ l, f l 0) / n := by exact sub_eq_zero.1 (centered_zero_of_spread f h i)

private lemma value_eq_of_spread {n : ℕ} (f : Rep (Fin n) 1) (h : spread f = 0) (i j : Fin n) :
    f i 0 = f j 0 := by exact eq_of_both (value_eq_mean f h i) (value_eq_mean f h j)

private lemma spread_ne_zero {n : ℕ} (f : Rep (Fin n) 1) (i j : Fin n) (h : f i 0 ≠ f j 0) :
    spread f ≠ 0 := by exact fun h1 => h (value_eq_of_spread f h1 i j)

private lemma spread_pos_of_ne {n : ℕ} (f : Rep (Fin n) 1) (i j : Fin n) (h : f i 0 ≠ f j 0) :
    0 < spread f := by exact lt_of_le_of_ne (spread_nonneg f) (Ne.symm (spread_ne_zero f i j h))

private lemma schedule_values_ne {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    scheduleRep n i 0 ≠ scheduleRep n j 0 := by exact fun h1 => h (schedule_injective i j h1)

private lemma fin_nontrivial {n : ℕ} (hn : 2 ≤ n) : Nontrivial (Fin n) := by exact Fin.nontrivial_iff_two_le.2 hn

private lemma pair_of_nontrivial {α : Type*} (h : Nontrivial α) : ∃ x y : α, x ≠ y := by exact h.exists_pair_ne

private lemma exists_two_points {n : ℕ} (hn : 2 ≤ n) : ∃ i j : Fin n, i ≠ j := by exact pair_of_nontrivial (fin_nontrivial hn)

private lemma schedule_spread_pos_of {n : ℕ} (i j : Fin n) (h : i ≠ j) : 0 < spread (scheduleRep n) := by exact spread_pos_of_ne _ i j (schedule_values_ne i j h)

private lemma schedule_spread_pos {n : ℕ} (hn : 2 ≤ n) : 0 < spread (scheduleRep n) := by
  (
    obtain ⟨i, j, hw⟩ := exists_two_points hn
    exact schedule_spread_pos_of i j hw
  )

private lemma one_div_sq_of_sq (r S : ℝ) (h : r ^ 2 = S) : (1 / r) ^ 2 = 1 / S := by
  subst h
  simp only [div_pow, one_pow]

private lemma inv_sqrt_sq (S : ℝ) (hS : 0 < S) : (1 / √S) ^ 2 = 1 / S := by exact one_div_sq_of_sq _ S (Real.sq_sqrt (by linarith))

private lemma one_div_mul_le (S : ℝ) (hS : 0 < S) : 1 / S * S ≤ 1 := by
  have goal' : (1 : ℝ) ≤ (1 : ℝ) := by linarith only []
  exact le_of_eq_of_le (by field_simp) (le_of_le_of_eq goal' (by ring1))

private lemma small_scale (S : ℝ) (hS : 0 < S) : (1 / √S) ^ 2 * S ≤ 1 := by
  have h_inst := inv_sqrt_sq S hS
  simp only [h_inst]
  exact one_div_mul_le ‹_› ‹_›

private lemma small_scale_pos (S : ℝ) (hS : 0 < S) : 0 < 1 / √S := by exact by positivity

private lemma schedule_neighborhoods {n : ℕ} (ε : ℝ) (hε : 0 < ε) :
    (∀ (x : Fin n) (k : ℕ), 0 < k → k ≤ n - 1 →
        (knnSet k Finset.univ (repDistSq (scheduleRep n)) x).card = k ∧
        mutualKnn k (knnSet k Finset.univ (repDistSq (scheduleRep n)) x)
          (knnSet k Finset.univ (repDistSq (onehotRep (scheduleRep n) ε)) x) = 1) := by
            (
              intro x k a a1
              exact ⟨scheduleRep_knnSet_card k a1 x, schedule_mutualKnn_eq_one ε hε k a a1 x⟩
            )

private lemma schedule_cka_pair {n : ℕ} (hn : 2 ≤ n) (ε : ℝ)
    (hs : ε ^ 2 * spread (scheduleRep n) ≤ 1) :
    0 < cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin (onehotRep (scheduleRep n) ε)) ∧
      cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin (onehotRep (scheduleRep n) ε)) ≤ 2 / √((n : ℝ) - 1) := by exact ⟨(cka_onehot_le hn _ ε (schedule_spread_pos hn) hs).1, (cka_onehot_le hn _ ε (schedule_spread_pos hn) hs).2⟩

private lemma schedule_cka_data {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε)
    (hs : ε ^ 2 * spread (scheduleRep n) ≤ 1) :
    (∀ (x : Fin n) (k : ℕ), 0 < k → k ≤ n - 1 →
        (knnSet k Finset.univ (repDistSq (scheduleRep n)) x).card = k ∧
        mutualKnn k (knnSet k Finset.univ (repDistSq (scheduleRep n)) x)
          (knnSet k Finset.univ (repDistSq (onehotRep (scheduleRep n) ε)) x) = 1) ∧
      0 < cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin (onehotRep (scheduleRep n) ε)) ∧
      cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin (onehotRep (scheduleRep n) ε)) ≤ 2 / √((n : ℝ) - 1) := by exact ⟨fun x k a a1 => ⟨(schedule_neighborhoods ε hε x k a a1).1, (schedule_neighborhoods ε hε x k a a1).2⟩, (schedule_cka_pair hn ε hs).1, (schedule_cka_pair hn ε hs).2⟩

private lemma schedule_cka_exists {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε)
    (hs : ε ^ 2 * spread (scheduleRep n) ≤ 1) :
    ∃ g : Rep (Fin n) (n + 1),
      (∀ (x : Fin n) (k : ℕ), 0 < k → k ≤ n - 1 →
        (knnSet k Finset.univ (repDistSq (scheduleRep n)) x).card = k ∧
        mutualKnn k (knnSet k Finset.univ (repDistSq (scheduleRep n)) x)
          (knnSet k Finset.univ (repDistSq g) x) = 1) ∧
      0 < cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin g) ∧
      cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin g) ≤ 2 / √((n : ℝ) - 1) := by exact ⟨_, fun x k a a1 => ⟨scheduleRep_knnSet_card k a1 x, schedule_mutualKnn_eq_one ε hε k a a1 x⟩, (schedule_cka_data hn ε hε hs).2.1, (schedule_cka_data hn ε hε hs).2.2⟩

private lemma schedule_scale_pos {n : ℕ} (hn : 2 ≤ n) : 0 < 1 / √(spread (scheduleRep n)) := by exact small_scale_pos _ (schedule_spread_pos hn)

private lemma schedule_scale_small {n : ℕ} (hn : 2 ≤ n) :
    (1 / √(spread (scheduleRep n))) ^ 2 * spread (scheduleRep n) ≤ 1 := by exact small_scale _ (schedule_spread_pos hn)

/-- **Local agreement with small CKA.** For every `n ≥ 2` some representation in dimension `n + 1`
has the same `k` nearest neighbors as the schedule at every point and for every `k` from `1` to
`n - 1`, and its linear CKA with the schedule is positive and at most `2 / √(n - 1)`. -/
theorem mutualKnn_one_cka_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ g : Rep (Fin n) (n + 1),
      (∀ (x : Fin n) (k : ℕ), 0 < k → k ≤ n - 1 →
        (knnSet k Finset.univ (repDistSq (scheduleRep n)) x).card = k ∧
        mutualKnn k (knnSet k Finset.univ (repDistSq (scheduleRep n)) x)
          (knnSet k Finset.univ (repDistSq g) x) = 1) ∧
      0 < cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin g) ∧
      cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin g) ≤ 2 / √((n : ℝ) - 1) := by exact schedule_cka_exists hn (1 / √(spread (scheduleRep n))) (schedule_scale_pos hn) (schedule_scale_small hn)

private lemma lt_sqrt_of_sq_lt (r m : ℝ) (hr : 0 ≤ r) (h : r ^ 2 < m) : r < √m := by exact (Real.lt_sqrt hr).2 h

private lemma two_lt_mul_of (r η : ℝ) (hη : 0 < η) (h : 2 / η < r) : 2 < r * η := by exact (div_lt_iff₀ hη).1 h

private lemma two_div_lt_of (r η : ℝ) (hr : 0 < r) (h : 2 < r * η) : 2 / r < η := by exact (div_lt_iff₀ hr).2 (by linarith)

private lemma div_swap_lt (r η : ℝ) (hη : 0 < η) (h : 2 / η < r) (hr : 0 < r) : 2 / r < η := by exact two_div_lt_of r η hr (two_lt_mul_of r η hη h)

private lemma two_div_pos (η : ℝ) (hη : 0 < η) : 0 < 2 / η := by exact by positivity

private lemma two_div_lt_sqrt (η : ℝ) (m : ℝ) (hm : (2 / η) ^ 2 < m) : 2 / η < √m := by exact Real.lt_sqrt_of_sq_lt hm

private lemma sqrt_pos_of_bound (η : ℝ) (hη : 0 < η) (m : ℝ) (hm : (2 / η) ^ 2 < m) : 0 < √m := by exact lt_trans (two_div_pos η hη) (two_div_lt_sqrt η m hm)

private lemma bound_tendsto_small (η : ℝ) (hη : 0 < η) (m : ℝ) (hm : (2 / η) ^ 2 < m) :
    2 / √m < η := by exact div_swap_lt _ η hη (two_div_lt_sqrt η m hm) (sqrt_pos_of_bound η hη m hm)

private lemma cast_add_two_le (M n : ℕ) (hn : M + 2 ≤ n) : (M : ℝ) + 2 ≤ n := by norm_cast at *

private lemma large_index (B : ℝ) (M n : ℕ) (h : B < M) (hn : M + 2 ≤ n) : B < (n : ℝ) - 1 := by linarith [cast_add_two_le M n hn]

private lemma large_index_all (B : ℝ) (M : ℕ) (h : B < M) :
    2 ≤ M + 2 ∧ ∀ n : ℕ, M + 2 ≤ n → B < (n : ℝ) - 1 := by exact ⟨Nat.le_add_left _ M, fun n => large_index B M n h⟩

private lemma exists_large_of (B : ℝ) (M : ℕ) (h : B < M) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → B < (n : ℝ) - 1 := by exact ⟨_, (large_index_all B M h).1, (large_index_all B M h).2⟩

private lemma exists_large_of_exists (B : ℝ) (h : ∃ M : ℕ, B < M) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → B < (n : ℝ) - 1 := by
      (
        obtain ⟨M, h1⟩ := h
        exact exists_large_of B M h1
      )

private lemma exists_large (B : ℝ) : ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → B < (n : ℝ) - 1 := by exact exists_large_of_exists B (exists_nat_gt B)

private lemma exists_large_nat (η : ℝ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → (2 / η) ^ 2 < (n : ℝ) - 1 := by exact exists_large _

private lemma lt_pair_of_bound {c b η : ℝ} (h : 0 < c ∧ c ≤ b) (hb : b < η) : 0 < c ∧ c < η := by exact ⟨h.1, by linarith⟩

private lemma schedule_cka_lt_pair {n : ℕ} (hn : 2 ≤ n) (ε : ℝ)
    (hs : ε ^ 2 * spread (scheduleRep n) ≤ 1) (η : ℝ) (hb : 2 / √((n : ℝ) - 1) < η) :
    0 < cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin (onehotRep (scheduleRep n) ε)) ∧
      cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin (onehotRep (scheduleRep n) ε)) < η := by exact ⟨(lt_pair_of_bound ⟨(schedule_cka_pair hn ε hs).1, (schedule_cka_pair hn ε hs).2⟩ hb).1, (lt_pair_of_bound ⟨(schedule_cka_pair hn ε hs).1, (schedule_cka_pair hn ε hs).2⟩ hb).2⟩

private lemma schedule_cka_lt_data {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε)
    (hs : ε ^ 2 * spread (scheduleRep n) ≤ 1) (η : ℝ) (hb : 2 / √((n : ℝ) - 1) < η) :
    (∀ (x : Fin n) (k : ℕ), 0 < k → k ≤ n - 1 →
        (knnSet k Finset.univ (repDistSq (scheduleRep n)) x).card = k ∧
        mutualKnn k (knnSet k Finset.univ (repDistSq (scheduleRep n)) x)
          (knnSet k Finset.univ (repDistSq (onehotRep (scheduleRep n) ε)) x) = 1) ∧
      0 < cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin (onehotRep (scheduleRep n) ε)) ∧
      cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin (onehotRep (scheduleRep n) ε)) < η := by exact ⟨fun x k a a1 => ⟨(schedule_neighborhoods ε hε x k a a1).1, (schedule_neighborhoods ε hε x k a a1).2⟩, (schedule_cka_lt_pair hn ε hs η hb).1, (schedule_cka_lt_pair hn ε hs η hb).2⟩

private lemma schedule_cka_lt_exists {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε)
    (hs : ε ^ 2 * spread (scheduleRep n) ≤ 1) (η : ℝ) (hb : 2 / √((n : ℝ) - 1) < η) :
    ∃ g : Rep (Fin n) (n + 1),
      (∀ (x : Fin n) (k : ℕ), 0 < k → k ≤ n - 1 →
        (knnSet k Finset.univ (repDistSq (scheduleRep n)) x).card = k ∧
        mutualKnn k (knnSet k Finset.univ (repDistSq (scheduleRep n)) x)
          (knnSet k Finset.univ (repDistSq g) x) = 1) ∧
      0 < cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin g) ∧
      cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin g) < η := by exact ⟨_, (schedule_cka_lt_data hn ε hε hs η hb).1, (schedule_cka_lt_data hn ε hε hs η hb).2.1, (schedule_cka_lt_data hn ε hε hs η hb).2.2⟩

private lemma collapse_bound {n : ℕ} (η : ℝ) (hη : 0 < η) (h : (2 / η) ^ 2 < (n : ℝ) - 1) :
    2 / √((n : ℝ) - 1) < η := by exact bound_tendsto_small η hη _ h

private lemma collapse_schedule {n : ℕ} (η : ℝ) (hη : 0 < η) (hn : 2 ≤ n) (h : (2 / η) ^ 2 < (n : ℝ) - 1) :
    ∃ g : Rep (Fin n) (n + 1),
      (∀ (x : Fin n) (k : ℕ), 0 < k → k ≤ n - 1 →
        (knnSet k Finset.univ (repDistSq (scheduleRep n)) x).card = k ∧
        mutualKnn k (knnSet k Finset.univ (repDistSq (scheduleRep n)) x)
          (knnSet k Finset.univ (repDistSq g) x) = 1) ∧
      0 < cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin g) ∧
      cka (gramMatrixFin (scheduleRep n)) (gramMatrixFin g) < η := by exact schedule_cka_lt_exists hn _ (schedule_scale_pos hn) (schedule_scale_small hn) η (collapse_bound η hη h)

private lemma collapse_at {n : ℕ} (η : ℝ) (hη : 0 < η) (hn : 2 ≤ n) (h : (2 / η) ^ 2 < (n : ℝ) - 1) :
    ∃ (f : Rep (Fin n) 1) (g : Rep (Fin n) (n + 1)),
      (∀ (x : Fin n) (k : ℕ), 0 < k → k ≤ n - 1 →
        (knnSet k Finset.univ (repDistSq f) x).card = k ∧
        mutualKnn k (knnSet k Finset.univ (repDistSq f) x)
          (knnSet k Finset.univ (repDistSq g) x) = 1) ∧
      0 < cka (gramMatrixFin f) (gramMatrixFin g) ∧ cka (gramMatrixFin f) (gramMatrixFin g) < η := by exact ⟨_, collapse_schedule η hη hn h⟩

private lemma exists_index_of {p : ℕ → Prop} {B : ℝ} (h : ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → B < (n : ℝ) - 1)
    (hp : ∀ n : ℕ, 2 ≤ n → B < (n : ℝ) - 1 → p n) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p n := by
      (
        obtain ⟨N, h1, h2⟩ := h
        exact ⟨N, fun n a => hp n (le_trans h1 a) (h2 n a)⟩
      )

private lemma collapse_all (η : ℝ) (hη : 0 < η) : ∀ n : ℕ, 2 ≤ n → (2 / η) ^ 2 < (n : ℝ) - 1 →
    ∃ (f : Rep (Fin n) 1) (g : Rep (Fin n) (n + 1)),
      (∀ (x : Fin n) (k : ℕ), 0 < k → k ≤ n - 1 →
        (knnSet k Finset.univ (repDistSq f) x).card = k ∧
        mutualKnn k (knnSet k Finset.univ (repDistSq f) x)
          (knnSet k Finset.univ (repDistSq g) x) = 1) ∧
      0 < cka (gramMatrixFin f) (gramMatrixFin g) ∧ cka (gramMatrixFin f) (gramMatrixFin g) < η := by
        (
          intro n a a1
          exact collapse_at η hη a a1
        )

/-- **CKA collapse under complete local agreement.** For every `η > 0` and all large `n` there are
two representations of `n` points whose neighborhoods agree at every point and for every `k` from
`1` to `n - 1`, while their linear CKA lies strictly between `0` and `η`. -/
theorem mutualKnn_one_cka_collapse (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (f : Rep (Fin n) 1) (g : Rep (Fin n) (n + 1)),
      (∀ (x : Fin n) (k : ℕ), 0 < k → k ≤ n - 1 →
        (knnSet k Finset.univ (repDistSq f) x).card = k ∧
        mutualKnn k (knnSet k Finset.univ (repDistSq f) x)
          (knnSet k Finset.univ (repDistSq g) x) = 1) ∧
      0 < cka (gramMatrixFin f) (gramMatrixFin g) ∧ cka (gramMatrixFin f) (gramMatrixFin g) < η := by
  exact exists_index_of (exists_large_nat η) (collapse_all η hη)

end PlatonicRep.ViewTopology
