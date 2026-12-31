-- SPDX-License-Identifier: MIT
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Mutual-kNN neighborhoods versus global metric scale

Neighborhoods defined by distance comparisons are invariant under strictly monotone distance warps.
Two configurations on a line agree on every distance comparison, although no similarity maps one to
the other and their linear CKA is below `1`.
-/

open Matrix

namespace PlatonicRep.ViewTopology

/-- Mutual-kNN overlap of two neighbor sets. -/
noncomputable def mutualKnn {α : Type*} [DecidableEq α] (k : ℕ) (Nf Ng : Finset α) : ℝ :=
  ((Nf ∩ Ng).card : ℝ) / (k : ℝ)

/-- The overlap is symmetric in the two neighbor sets. -/
theorem mutualKnn_comm {α : Type*} [DecidableEq α] (k : ℕ) (Nf Ng : Finset α) :
    mutualKnn k Nf Ng = mutualKnn k Ng Nf := by simp only [mutualKnn, Finset.inter_comm]

private lemma ratio_nonneg (a k : ℕ) : 0 ≤ (a : ℝ) / k := by exact by positivity

private lemma ratio_le_one (a k : ℕ) (h : (a : ℝ) ≤ k) : (a : ℝ) / k ≤ 1 := by exact div_le_one_of_le₀ h (by linarith)

private lemma ratio_unit (a k : ℕ) (hk : 0 < k) (h : a ≤ k) :
    0 ≤ (a : ℝ) / k ∧ (a : ℝ) / k ≤ 1 := by exact ⟨ratio_nonneg a k, ratio_le_one a k (Nat.cast_le.2 h)⟩

private lemma card_inter_le_of {α : Type*} [DecidableEq α] (k : ℕ) (A B : Finset α) (h : A.card = k) :
    (A ∩ B).card ≤ k := by
      subst h
      simp only [Finset.card_le_card, Finset.inter_subset_left]

/-- For neighbor sets with exactly `k > 0` points the overlap lies in `[0, 1]`. -/
theorem mutualKnn_mem_unit_interval {α : Type*} [DecidableEq α] (k : ℕ) (hk : 0 < k)
    (Nf Ng : Finset α) (hf : Nf.card = k) (hg : Ng.card = k) :
    0 ≤ mutualKnn k Nf Ng ∧ mutualKnn k Nf Ng ≤ 1 := by exact ⟨(ratio_unit _ k hk (card_inter_le_of k Nf Ng hf)).1, (ratio_unit _ k hk (card_inter_le_of k Nf Ng hf)).2⟩

private lemma inter_eq_left_of_card {α : Type*} [DecidableEq α] (A B : Finset α)
    (h : A.card ≤ (A ∩ B).card) : A ∩ B = A := by exact Finset.eq_of_subset_of_card_le Finset.inter_subset_left h

private lemma inter_eq_right_of_card {α : Type*} [DecidableEq α] (A B : Finset α)
    (h : B.card ≤ (A ∩ B).card) : A ∩ B = B := by exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right h

private lemma inter_eq_left' {α : Type*} [DecidableEq α] (k : ℕ) (A B : Finset α) (hA : A.card = k)
    (h : (A ∩ B).card = k) : A ∩ B = A := by exact inter_eq_left_of_card A B (by omega)

private lemma inter_eq_right' {α : Type*} [DecidableEq α] (k : ℕ) (A B : Finset α) (hB : B.card = k)
    (h : (A ∩ B).card = k) : A ∩ B = B := by exact inter_eq_right_of_card A B (by omega)

private lemma eq_of_inter {α : Type*} [DecidableEq α] (A B : Finset α) (h₁ : A ∩ B = A)
    (h₂ : A ∩ B = B) : A = B := by classical (try simp only at *) <;> grind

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
    mutualKnn k A B = 1 ↔ (A ∩ B).card = k := by apply ratio_one <;> assumption

private lemma card_inter_of_eq {α : Type*} [DecidableEq α] (k : ℕ) (A B : Finset α) (hA : A.card = k)
    (h : A = B) : (A ∩ B).card = k := by
      subst hA
      subst h
      simpa using Finset.inter_self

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

private lemma warp_lt {α : Type*} (distf distg : α → α → ℝ) (ψ : ℝ → ℝ)
    (hψ : StrictMono ψ) (h : ∀ x y, distg x y = ψ (distf x y)) (x y z : α) :
    distg x y < distg x z ↔ distf x y < distf x z := by
      constructor
      · intro h1
        refine (StrictMono.lt_iff_lt hψ).mp ((StrictMono.lt_iff_lt hψ).mp ((StrictMono.lt_iff_lt hψ).mp ((StrictMono.lt_iff_lt hψ).mp ((StrictMono.lt_iff_lt hψ).mp ?_))))
        aesop (add safe StrictMono.lt_iff_lt)
      · intro h1
        aesop (add safe StrictMono.lt_iff_lt)

/-- A strictly monotone warp keeps every comparison. -/
theorem isCloserThan_warp_iff {α : Type*} (distf distg : α → α → ℝ) (ψ : ℝ → ℝ)
    (hψ : StrictMono ψ) (h : ∀ x y, distg x y = ψ (distf x y)) (x y z : α) :
    IsCloserThan distg x y z ↔ IsCloserThan distf x y z := by apply warp_lt <;> assumption

private lemma isCloserThan_warp_eq {α : Type*} (distf distg : α → α → ℝ) (ψ : ℝ → ℝ)
    (hψ : StrictMono ψ) (h : ∀ x y, distg x y = ψ (distf x y)) :
    IsCloserThan distg = IsCloserThan distf := by aesop (add safe isCloserThan_warp_iff)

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

private lemma mutualKnn_of_eq {α : Type*} [DecidableEq α] (k : ℕ) (hk : 0 < k) (A B : Finset α)
    (hA : A.card = k) (h : B = A) : mutualKnn k A B = 1 := by
      subst hA
      subst h
      rw [mutualKnn_self] <;> first | positivity | ring

/-- Perfect mutual-kNN alignment under any strictly monotone warp, if the neighborhood has exactly
`k` points, that is, without a tie at the border. -/
theorem mutualKnn_warp_eq_one {α : Type*} [DecidableEq α] (k : ℕ) (hk : 0 < k) (U : Finset α)
    (distf distg : α → α → ℝ) (ψ : ℝ → ℝ) (hψ : StrictMono ψ)
    (h : ∀ x y, distg x y = ψ (distf x y)) (x : α) (hcard : (knnSet k U distf x).card = k) :
    mutualKnn k (knnSet k U distf x) (knnSet k U distg x) = 1 := by exact mutualKnn_of_eq k hk _ _ hcard (knnSet_warp k U distf distg ψ hψ h x)

/-! ### Separation of ordinal and metric alignment -/

/-- A representation of the inputs `α` by `d` real features. -/
abbrev Rep (α : Type*) (d : ℕ) := α → (Fin d → ℝ)

/-- Squared Euclidean distance induced by a representation. -/
def repDistSq {α : Type*} {d : ℕ} (f : Rep α d) (x y : α) : ℝ :=
  (f x - f y) ⬝ᵥ (f x - f y)

/-- Empirical Gram matrix of a representation of `n` points. -/
def gramMatrix {n d : ℕ} (f : Rep (Fin n) d) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => f i ⬝ᵥ f j

/-- Double centering. -/
noncomputable def centerMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    K i j - (∑ l, K i l) / n - (∑ k, K k j) / n + (∑ k, ∑ l, K k l) / (n : ℝ) ^ 2

/-- Frobenius inner product. -/
def frobInner {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, K i j * L i j

/-- Linear centered kernel alignment. -/
noncomputable def cka {n : ℕ} (K L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobInner (centerMatrix K) (centerMatrix L) /
    √(frobInner (centerMatrix K) (centerMatrix K) * frobInner (centerMatrix L) (centerMatrix L))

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
  apply Or.rotate <;> (try assumption) <;> first | assumption | solve_by_elim (maxDepth := 3) | linarith | positivity | omega | (norm_num; done) | fun_prop | (intros; positivity) | (norm_cast; exact le_top) | (first | apply pow_pos | apply pow_le_one₀ | apply one_le_pow₀) <;> linarith | skip

private lemma eq_three2 (u v : Fin 3 → ℝ) (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (i : Fin 3)
    (hi : i = 0 ∨ i = 1 ∨ i = 2) : u i = v i := by grind (splits := 4) (ematch := 3)

private lemma eq_three (u v : Fin 3 → ℝ) (h : u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2) (i : Fin 3) :
    u i = v i := by exact eq_three2 u v h.1 h.2.1 h.2.2 i (fin3_cases i)

private lemma lineF_ent : lineF 0 0 = (((![0, 1, 3] : Fin 3 → ℤ) 0 : ℤ) : ℝ) ∧
    lineF 1 0 = (((![0, 1, 3] : Fin 3 → ℤ) 1 : ℤ) : ℝ) ∧
    lineF 2 0 = (((![0, 1, 3] : Fin 3 → ℤ) 2 : ℤ) : ℝ) := by simp [lineF]

private lemma lineG_ent : lineG 0 0 = (((![0, 1, 4] : Fin 3 → ℤ) 0 : ℤ) : ℝ) ∧
    lineG 1 0 = (((![0, 1, 4] : Fin 3 → ℤ) 1 : ℤ) : ℝ) ∧
    lineG 2 0 = (((![0, 1, 4] : Fin 3 → ℤ) 2 : ℤ) : ℝ) := by simp [lineG]

private lemma lineF_int2 (i : Fin 3) (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    lineF i 0 = (((![0, 1, 3] : Fin 3 → ℤ) i : ℤ) : ℝ) := by aesop (add safe lineF)

private lemma lineF_int (i : Fin 3) : lineF i 0 = (((![0, 1, 3] : Fin 3 → ℤ) i : ℤ) : ℝ) := by exact lineF_int2 i (fin3_cases i)

private lemma lineG_int2 (i : Fin 3) (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    lineG i 0 = (((![0, 1, 4] : Fin 3 → ℤ) i : ℤ) : ℝ) := by aesop (add safe lineG)

private lemma lineG_int (i : Fin 3) : lineG i 0 = (((![0, 1, 4] : Fin 3 → ℤ) i : ℤ) : ℝ) := by exact lineG_int2 i (fin3_cases i)

private lemma fun_two (u v : Fin 3 → Fin 3 → ℤ) (h : u = v) (i j : Fin 3) : u i j = v i j := by
  subst h
  exact Eq.refl (u i j)

private lemma tableF_int_fun : (fun i j => ((![0, 1, 3] : Fin 3 → ℤ) i - (![0, 1, 3] : Fin 3 → ℤ) j) ^ 2) =
    fun i j => (tableF i j : ℤ) := by
      funext i
      fin_cases i <;> (funext i; fin_cases i <;> rfl)

private lemma tableF_int2 (i j : Fin 3) (hi : i = 0 ∨ i = 1 ∨ i = 2) (hj : j = 0 ∨ j = 1 ∨ j = 2) :
    ((![0, 1, 3] : Fin 3 → ℤ) i - (![0, 1, 3] : Fin 3 → ℤ) j) ^ 2 = (tableF i j : ℤ) := by aesop (add safe PlatonicRep.ViewTopology.tableF)

private lemma tableF_int (i j : Fin 3) :
    ((![0, 1, 3] : Fin 3 → ℤ) i - (![0, 1, 3] : Fin 3 → ℤ) j) ^ 2 = (tableF i j : ℤ) := by exact tableF_int2 i j (fin3_cases i) (fin3_cases j)

private lemma tableG_int_fun : (fun i j => ((![0, 1, 4] : Fin 3 → ℤ) i - (![0, 1, 4] : Fin 3 → ℤ) j) ^ 2) =
    fun i j => (tableG i j : ℤ) := by
      funext i
      fin_cases i <;> (funext i; fin_cases i <;> rfl)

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

private lemma valuesF_strictMono : StrictMono (![0, 1, 4, 9] : Fin 4 → ℕ) := by simpa using Fin.strictMono_iff_lt_succ

private lemma valuesG_strictMono : StrictMono (![0, 1, 9, 16] : Fin 4 → ℕ) := by simpa using Fin.strictMono_iff_lt_succ

private lemma tableF_rank (i j : Fin 3) : tableF i j = ![0, 1, 4, 9] (pairRank i j) := by simp [tableF_rank_fun]

private lemma tableG_rank (i j : Fin 3) : tableG i j = ![0, 1, 9, 16] (pairRank i j) := by simp [tableG_rank_fun]

private lemma ord_glue (a b c d : ℝ) (m n p q : ℕ) (ha : a = (m : ℝ)) (hb : b = (n : ℝ)) (hc : c = (p : ℝ))
    (hd : d = (q : ℝ)) (h : m < n ↔ p < q) : a < b ↔ c < d := by
      constructor
      · intro h1
        aesop (add safe Nat.cast_lt)
      · intro h1
        subst ha
        subst hb
        subst hc
        subst hd
        aesop (add safe Nat.cast_lt)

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
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      module

private lemma smul_dot_self {d : ℕ} (c : ℝ) (w : Fin d → ℝ) :
    (c • w) ⬝ᵥ (c • w) = c ^ 2 * (w ⬝ᵥ w) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring1

private lemma mulVec_dotProduct_mulVec {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1)
    (u v : Fin d → ℝ) : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by simp_all [dotProduct_mulVec, vecMul_mulVec]

private lemma orth_dot_self {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (w : Fin d → ℝ) :
    (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w := by exact mulVec_dotProduct_mulVec Q hQ w w

private lemma sim_glue {d : ℕ} (c : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (x w : Fin d → ℝ)
    (e : x = c • (Q *ᵥ w)) (h : (c • (Q *ᵥ w)) ⬝ᵥ (c • (Q *ᵥ w)) = c ^ 2 * ((Q *ᵥ w) ⬝ᵥ (Q *ᵥ w)))
    (o : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w) : x ⬝ᵥ x = c ^ 2 * (w ⬝ᵥ w) := by
      subst e
      exact Eq.trans h (congrArg (HMul.hMul (c ^ 2)) o)

private lemma sgA {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) (e : x = c • y) : x ⬝ᵥ x = c ^ 2 * (y ⬝ᵥ y) := by
  subst e
  apply smul_dot_self

private lemma sgB {d : ℕ} (s : ℝ) (x y w : Fin d → ℝ) (e : x ⬝ᵥ x = s * (y ⬝ᵥ y)) (o : y ⬝ᵥ y = w ⬝ᵥ w) :
    x ⬝ᵥ x = s * (w ⬝ᵥ w) := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, smul_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, vecMul_vecMulVec, op_smul_eq_smul, mulVec_mulVec, vecMul_vecMul, one_mulVec, vecMul_one, add_mulVec, sub_mulVec, smul_mulVec, mulVec_add, mulVec_sub, mulVec_smul, add_vecMul, sub_vecMul, smul_vecMul, vecMul_add, vecMul_sub, vecMul_smul, vecMulVec_add, vecMulVec_sub, add_vecMulVec, sub_vecMulVec, ← dotProduct_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, e, o]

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

private lemma rep_glue {d : ℕ} (x y x' y' : Fin d → ℝ) (r : ℝ) (hx : x = x') (hy : y = y')
    (h : (x' - y') ⬝ᵥ (x' - y') = r) : (x - y) ⬝ᵥ (x - y) = r := by
      subst hx
      subst hy
      subst h
      exact Eq.refl ((x - y) ⬝ᵥ (x - y))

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

private lemma no_three {α β γ : Type*} (P : α → β → γ → Prop) (h : ∀ a b c, P a b c → False) :
    ¬ ∃ a b c, P a b c := by
      intro h1
      obtain ⟨x, h1w⟩ := h1
      obtain ⟨b, h1ww⟩ := h1w
      obtain ⟨c, h1www⟩ := h1ww
      have h_fc1 : False := h x b c h1www
      exact h_fc1

private lemma no_threeF {α β γ : Type*} (P : α → β → γ → Prop) (h : ∀ a b c, P a b c → False)
    (e : ∃ a b c, P a b c) : False := by
      obtain ⟨x, ew⟩ := e
      obtain ⟨b, eww⟩ := ew
      obtain ⟨c, ewww⟩ := eww
      have h_fc1 : False := h x b c ewww
      exact h_fc1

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

private lemma gram_one (f : Rep (Fin 3) 1) (i j : Fin 3) : gramMatrix f i j = f i 0 * f j 0 := by exact dot_fin_one _ _

private lemma center_three (K : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    centerMatrix K i j = K i j - (K i 0 + K i 1 + K i 2) / ((3 : ℕ) : ℝ)
      - (K 0 j + K 1 j + K 2 j) / ((3 : ℕ) : ℝ)
      + (K 0 0 + K 0 1 + K 0 2 + (K 1 0 + K 1 1 + K 1 2) + (K 2 0 + K 2 1 + K 2 2))
        / ((3 : ℕ) : ℝ) ^ 2 := by simp only [centerMatrix, Fin.sum_univ_three, of_apply]

private lemma center_ring (a b c x y : ℝ) :
    x * y - (x * a + x * b + x * c) / ((3 : ℕ) : ℝ) - (a * y + b * y + c * y) / ((3 : ℕ) : ℝ)
      + (a * a + a * b + a * c + (b * a + b * b + b * c) + (c * a + c * b + c * c))
        / ((3 : ℕ) : ℝ) ^ 2 = (x - (a + b + c) / 3) * (y - (a + b + c) / 3) := by rw [Nat.cast_ofNat] <;> ring

private lemma eq_glue (x y z : ℝ) (h : x = y) (h' : y = z) : x = z := by exact by linarith

private lemma center_gram_expand (f : Rep (Fin 3) 1) (i j : Fin 3) :
    centerMatrix (gramMatrix f) i j =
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
    centerMatrix (gramMatrix f) i j =
      (f i 0 - (f 0 0 + f 1 0 + f 2 0) / 3) * (f j 0 - (f 0 0 + f 1 0 + f 2 0) / 3) := by exact center_ring2 _ _ _ _ _ _ (center_gram_expand f i j)

private lemma frob_outer_ring (a b c x y z : ℝ) :
    a * a * (x * x) + a * b * (x * y) + a * c * (x * z)
      + (b * a * (y * x) + b * b * (y * y) + b * c * (y * z))
      + (c * a * (z * x) + c * b * (z * y) + c * c * (z * z)) = (a * x + b * y + c * z) ^ 2 := by
  linarith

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
    ∀ i j, centerMatrix (gramMatrix f) i j = lineCenter f i * lineCenter f j := by apply center_gram_one

private lemma center_gram_of (f : Rep (Fin 3) 1) :
    centerMatrix (gramMatrix f) = Matrix.of fun i j => lineCenter f i * lineCenter f j := by aesop (add safe center_gram_outer)

private lemma frob_congr (K L A B : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (hK : K = A) (hL : L = B)
    (h : frobInner A B = r) : frobInner K L = r := by
      subst hK
      subst hL
      subst h
      exact Eq.refl (frobInner K L)

private lemma fcv1 (f g : Rep (Fin 3) 1) :
    frobInner (centerMatrix (gramMatrix f)) (centerMatrix (gramMatrix g)) =
      frobInner (Matrix.of fun i j => lineCenter f i * lineCenter f j)
        (Matrix.of fun i j => lineCenter g i * lineCenter g j) := by simp [center_gram_of]

private lemma frob_center_vec (f g : Rep (Fin 3) 1) :
    frobInner (centerMatrix (gramMatrix f)) (centerMatrix (gramMatrix g)) =
      (lineCenter f 0 * lineCenter g 0 + lineCenter f 1 * lineCenter g 1
        + lineCenter f 2 * lineCenter g 2) ^ 2 := by exact frob_congr _ _ _ _ _ (center_gram_of f) (center_gram_of g) (frob_expl _ _)

private lemma frobv_FG :
    frobInner (centerMatrix (gramMatrix lineF)) (centerMatrix (gramMatrix lineG)) =
      (((0 - (0 + 1 + 3) / 3) * (0 - (0 + 1 + 4) / 3))
        + ((1 - (0 + 1 + 3) / 3) * (1 - (0 + 1 + 4) / 3))
        + ((3 - (0 + 1 + 3) / 3) * (4 - (0 + 1 + 4) / 3)) : ℝ) ^ 2 := by exact frob_center_vec _ _

private lemma frobv_FF :
    frobInner (centerMatrix (gramMatrix lineF)) (centerMatrix (gramMatrix lineF)) =
      (((0 - (0 + 1 + 3) / 3) * (0 - (0 + 1 + 3) / 3))
        + ((1 - (0 + 1 + 3) / 3) * (1 - (0 + 1 + 3) / 3))
        + ((3 - (0 + 1 + 3) / 3) * (3 - (0 + 1 + 3) / 3)) : ℝ) ^ 2 := by exact frob_center_vec _ _

private lemma frobv_GG :
    frobInner (centerMatrix (gramMatrix lineG)) (centerMatrix (gramMatrix lineG)) =
      (((0 - (0 + 1 + 4) / 3) * (0 - (0 + 1 + 4) / 3))
        + ((1 - (0 + 1 + 4) / 3) * (1 - (0 + 1 + 4) / 3))
        + ((4 - (0 + 1 + 4) / 3) * (4 - (0 + 1 + 4) / 3)) : ℝ) ^ 2 := by exact frob_center_vec _ _

private lemma frob_line_FG :
    frobInner (centerMatrix (gramMatrix lineF)) (centerMatrix (gramMatrix lineG)) = 361 / 9 := by
  rw [frobv_FG] <;> ring

private lemma frob_line_FF :
    frobInner (centerMatrix (gramMatrix lineF)) (centerMatrix (gramMatrix lineF)) = 196 / 9 := by
  rw [frobv_FF] <;> ring

private lemma frob_line_GG :
    frobInner (centerMatrix (gramMatrix lineG)) (centerMatrix (gramMatrix lineG)) = 676 / 9 := by
  rw [PlatonicRep.ViewTopology.frobv_GG] <;> first | positivity | ring

private lemma sqrt_line : √((196 / 9 : ℝ) * (676 / 9)) = 364 / 9 := by exact by linarith

private lemma cka_ratio : (361 / 9 : ℝ) / (364 / 9) = 361 / 364 := by norm_num

private lemma line_cka_value : cka (gramMatrix lineF) (gramMatrix lineG) = 361 / 364 := by simp only [PlatonicRep.ViewTopology.cka, PlatonicRep.ViewTopology.frob_line_FG, PlatonicRep.ViewTopology.frob_line_FF, PlatonicRep.ViewTopology.frob_line_GG, PlatonicRep.ViewTopology.sqrt_line, PlatonicRep.ViewTopology.cka_ratio]

/-- CKA of the two configurations is strictly between `0` and `1`. -/
theorem line_cka_lt_one :
    0 < cka (gramMatrix lineF) (gramMatrix lineG) ∧
      cka (gramMatrix lineF) (gramMatrix lineG) < 1 := by
        refine ⟨?_, ?_⟩
        · simp [line_cka_value]
        · linarith [line_cka_value]

private lemma line_cka_lt : cka (gramMatrix lineF) (gramMatrix lineG) < 1 := by linarith [line_cka_value]

/-- **Ordinal alignment without isometry.** Some pair of configurations agrees on every distance
comparison, although no positive scale matches the distances and CKA stays below `1`. -/
theorem ordinal_alignment_without_isometry :
    ∃ f g : Rep (Fin 3) 1,
      (∀ i j k l, repDistSq f i j < repDistSq f k l ↔ repDistSq g i j < repDistSq g k l) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∀ i j, repDistSq g i j = c * repDistSq f i j) ∧
      (¬ ∃ (c : ℝ) (Q : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ),
        0 < c ∧ Qᵀ * Q = 1 ∧ ∀ i, g i = c • (Q *ᵥ f i) + b) ∧
      cka (gramMatrix f) (gramMatrix g) < 1 := by exact ⟨_, _, line_ordinal_agreement, line_not_proportional, line_no_similarity, line_cka_lt⟩

private lemma tie_a : repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 0 1 = 1 := by simp [repDistSq_one]

private lemma tie_b0 : ((1 : ℝ) - 2) ^ 2 = 1 := by norm_num

private lemma tie_b1 : repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 1 2 = ((1 : ℝ) - 2) ^ 2 := by exact repDistSq_one _ _ _

private lemma tie_b : repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 1 2 = 1 := by simp only [tie_b1, tie_b0]

private lemma tie_c : repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) 0 1 = 1 := by exact lF01

private lemma tie_d : repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) 1 2 = 4 := by exact lF12

private lemma tie_glue (a b c d : ℝ) (ha : a = 1) (hb : b = 1) (hc : c = 1) (hd : d = 4) :
    ¬ (a < b ↔ c < d) := by
      intro h
      subst ha
      subst hb
      subst hc
      subst hd
      norm_num at *

private lemma tie_glueF (a b c d : ℝ) (ha : a = 1) (hb : b = 1) (hc : c = 1) (hd : d = 4)
    (h : a < b ↔ c < d) : False := by exact tie_glue a b c d ha hb hc hd h

private lemma lt_one_one (a b : ℝ) (ha : a = 1) (hb : b = 1) (h : a < b) : False := by
  subst ha
  subst hb
  norm_num at *

private lemma lt_one_four (a b : ℝ) (ha : a = 1) (hb : b = 4) : a < b := by exact lt_of_lt_of_eq (lt_of_eq_of_lt ha (show 1 < 4 from by linarith only)) (Eq.symm hb)

private lemma tie_ab (h : repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 0 1 <
    repDistSq (![![0], ![1], ![2]] : Rep (Fin 3) 1) 1 2) : False := by exact lt_one_one _ _ tie_a tie_b h

private lemma tie_cd : repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) 0 1 <
    repDistSq (![![0], ![1], ![3]] : Rep (Fin 3) 1) 1 2 := by exact lt_one_four _ _ tie_c tie_d

private lemma iff_absurd (p q : Prop) (hp : p → False) (hq : q) (h : p ↔ q) : False := by exact of_eq_true (Eq.trans (Eq.symm (eq_false hp)) (Eq.trans (propext h) (eq_true hq)))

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

end PlatonicRep.ViewTopology
