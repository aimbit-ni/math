-- SPDX-License-Identifier: MIT
import XAlgoAudit.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace XAlgoAudit.Sparse
open NormedSpace
open scoped RealInnerProductSpace
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
abbrev Vec (Ω : Type*) := EuclideanSpace ℝ Ω

/-- A support selected from positive entries. Equal scores allow either tie order. -/
def Top (x : Vec Ω) (s : Finset Ω) (k : ℕ) : Prop :=
  s.card = min k (Finset.univ.filter (fun i => 0 < x i)).card ∧
  (∀ i ∈ s, 0 < x i) ∧ ∀ i ∈ s, ∀ j ∉ s, x j ≤ x i

def keep (s : Finset Ω) (x : Vec Ω) : Vec Ω :=
  WithLp.toLp 2 (fun i => if i ∈ s then x i else 0)

def above (x : Vec Ω) (t : ℝ) := Finset.univ.filter (fun i => t ≤ x i)

theorem topCap {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x : Vec Ω) (s : Finset Ω) (k : ℕ) (h : Top x s k) :
    s.card ≤ k := by
      have h_1 := h.left
      omega

theorem topStrict {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x : Vec Ω) (s : Finset Ω) (k : ℕ) (h : Top x s k)
    (i j : Ω) (hi : i ∈ s) (hij : x i < x j) : j ∈ s := by
      unfold Top at h
      grind

theorem thresholdNested {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x : Vec Ω) (a b : ℝ) (h : a ≤ b) :
    above x b ⊆ above x a := by
      simp [above, Finset.subset_iff]
      grind

theorem thresholdTie (x : Vec Ω) (i : Ω) : keep (above x (x i)) x i = x i := by simp_all [XAlgoAudit.Sparse.keep, XAlgoAudit.Sparse.above]

theorem maskComposition {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (s t : Finset Ω) (x : Vec Ω) :
    keep s (keep t x) = keep (s ∩ t) x := by
      simp [keep]
      grind

theorem tailEnergy (s : Finset Ω) (x : Vec Ω) :
    ‖x - keep s x‖ ^ 2 = ∑ i, if i ∈ s then 0 else (x i)^2 := by
      simp only [EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [keep, hi]

theorem energySplit (s : Finset Ω) (x : Vec Ω) :
    ‖x - keep s x‖ ^ 2 + ‖keep s x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [keep, hi]

theorem pruningContractive (s : Finset Ω) (x : Vec Ω) :
    ‖keep s x‖ ≤ ‖x‖ := by nlinarith [energySplit s x, sq_nonneg ‖x - keep s x‖, norm_nonneg x, norm_nonneg (keep s x)]

theorem tailRadius (s : Finset Ω) (x : Vec Ω) :
    ‖x - keep s x‖ = Real.sqrt (‖x‖ ^ 2 - ‖keep s x‖ ^ 2) := by rw [← energySplit s x, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg _)]

theorem topCoordinate (x : Vec Ω) (s : Finset Ω) (k : ℕ) (h : Top x s k)
    (hx : ∀ j, 0 ≤ x j) (i : Ω) (hi : i ∈ s) (j : Ω) :
    (x j - keep s x j)^2 ≤ (x i)^2 := by by_cases hj : j ∈ s <;> simp [keep, hj] <;> first | positivity | exact pow_le_pow_left₀ (hx j) (h.2.2 i hi j hj) 2

theorem topError (x : Vec Ω) (s : Finset Ω) (k : ℕ) (h : Top x s k)
    (hx : ∀ j, 0 ≤ x j) (i : Ω) (hi : i ∈ s) :
    ‖x - keep s x‖ ^ 2 ≤ ∑ j : Ω, if j ∈ s then 0 else (x i)^2 := by
      rw [tailEnergy]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j ∈ s <;> simp [hj]
      exact pow_le_pow_left₀ (hx j) (h.2.2 i hi j hj) 2

theorem dotSplit {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x y u v : Vec Ω) :
    ⟪x,y⟫ - ⟪u,v⟫ = ⟪x-u,y⟫ + ⟪u,y-v⟫ := by
      simp only [inner_sub_left, inner_sub_right]
      ring

theorem dotDistortion {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x y u v : Vec Ω) :
    |⟪x,y⟫ - ⟪u,v⟫| ≤ ‖x-u‖*‖y‖ + ‖u‖*‖y-v‖ := by
      have total : |⟪x, y⟫ - ⟪u, v⟫| ≤ ‖u‖ * ‖y - v‖ + ‖x - u‖ * ‖y‖ := by rw [show ⟪x, y⟫ - ⟪u, v⟫ = inner ℝ u (y - v) + inner ℝ (x - u) y by (simp only [inner_sub_left, inner_sub_right]; ring1)]; exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
      linarith only [total]

theorem sparseDistortion (x y : Vec Ω) (s t : Finset Ω) :
    |⟪x,y⟫ - ⟪keep s x,keep t y⟫| ≤
      ‖x-keep s x‖*‖y‖ + ‖x‖*‖y-keep t y‖ := by
        apply (dotDistortion x y (keep s x) (keep t y)).trans
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pruningContractive s x) (norm_nonneg _))

def cosine (interest producer : Vec Ω) := ⟪normalize interest, normalize producer⟫

theorem cosineScore {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x y : Vec Ω) : cosine x y = ⟪x,y⟫ / ‖x‖ / ‖y‖ := by
  simp only [cosine, NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv]
  ring

theorem cosineRange {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x y : Vec Ω) (hx : x ≠ 0) (hy : y ≠ 0) :
    |cosine x y| ≤ 1 := by simpa [cosine, norm_normalize hx, norm_normalize hy] using abs_real_inner_le_norm (normalize x) (normalize y)

theorem cosineScale {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x y : Vec Ω) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    cosine (a • x) (b • y) = cosine x y := by simp [cosine, normalize_smul_of_pos ha, normalize_smul_of_pos hb]

theorem correction {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x y : Vec Ω) (hy : y ≠ 0) :
    ‖y - ‖x‖ • normalize y‖ = |‖y‖ - ‖x‖| := by
      have e := norm_smul (‖y‖ - ‖x‖) (normalize y)
      rw [sub_smul, norm_smul_normalize, norm_normalize hy, mul_one, Real.norm_eq_abs] at e
      exact e

theorem normalStability (x y : Vec Ω) (hy : y ≠ 0) :
    ‖x‖ * ‖normalize x - normalize y‖ ≤ 2 * ‖x-y‖ := by
      rw [← Real.norm_of_nonneg (norm_nonneg x), ← norm_smul, smul_sub, norm_smul_normalize]
      have e := dist_triangle x y (‖x‖ • NormedSpace.normalize y)
      simp only [dist_eq_norm, correction x y hy] at e
      linarith [abs_norm_sub_norm_le y x, norm_sub_rev y x]

theorem pruneStability (x : Vec Ω) (s : Finset Ω) (hx : x ≠ 0) (hs : keep s x ≠ 0) :
    ‖normalize x - normalize (keep s x)‖ ≤ 2 * ‖x-keep s x‖ / ‖x‖ := by
      rw [le_div_iff₀ (norm_pos_iff.mpr hx), mul_comm]
      exact normalStability x _ hs

/-- Cosine score from a dot product and two norms. It is `0` if one of the norms is `0`, by Mathlib's convention. -/
def observed (dot sourceNorm hitNorm : ℝ) := dot / sourceNorm / hitNorm

theorem annInflation : observed 3 1 3 = 1 ∧ observed 3 1 5 = 3/5 := by
  refine ⟨?_, ?_⟩
  · norm_num [observed]
  · norm_num [observed]

theorem annThreshold : observed 3 1 5 < 4/5 ∧ 4/5 ≤ observed 3 1 3 := by
  refine ⟨?_, ?_⟩
  · norm_num [observed]
  · norm_num [observed]

end XAlgoAudit.Sparse

namespace XAlgoAudit.Calibration

/-- Existence of both strict neighbours on a finite threshold grid. -/
def bracket (g : Finset ℝ) (x : ℝ) :=
  (∃ l ∈ g, l < x) ∧ ∃ r ∈ g, x < r

def inBin (l r x : ℝ) := l ≤ x ∧ x < r
def ratio (positive total upper : ℝ) := if total = 0 then upper else positive/total

theorem lowerEndpoint (g : Finset ℝ) (h : ∀ i ∈ g, 0 ≤ i) : ¬bracket g 0 := by
  intro h1
  simp [bracket] at *; grind

theorem upperEndpoint (g : Finset ℝ) (h : ∀ i ∈ g, i ≤ 1) : ¬bracket g 1 := by
  intro h1
  simp [bracket] at *; grind

theorem strictGridTie (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    bracket {0,x,1} x := by simp [bracket] at *; grind

theorem pooledTie : inBin 0 1 (1/4) ∧ inBin 0 1 (3/4) ∧
    ¬inBin 0 (1/2) (3/4) ∧ ¬inBin (1/2) 1 (1/4) := by
      refine ⟨?_, ?_⟩
      · simp [inBin] at *; grind
      · refine ⟨?_, ?_⟩
        · simp [inBin] at *; grind
        · refine ⟨?_, ?_⟩
          · intro h
            simp [inBin] at *; grind
          · intro h
            simp [inBin] at *; grind

theorem binDisjoint (a b c x : ℝ) (h : inBin a b x) : ¬inBin b c x := by
  intro h1
  have h_2 := h.right
  have h1_3 := h1.left
  linarith

theorem selfInclusion (l r x : ℝ) (hl : l < x) (hr : x < r) : inBin l r x := by simp [inBin] at *; grind

theorem sizeCancellation (p n w : ℝ) (hw : 0 < w) (hn : 0 < n) :
    ratio (p*w) (n*w) 1 = p/n := by
      rw [ratio, if_neg (mul_pos hn hw).ne']
      field_simp

theorem rateRange (p n u : ℝ) (hp : 0 ≤ p) (h : p ≤ n) (hu : 0 ≤ u) (hv : u ≤ 1) :
    0 ≤ ratio p n u ∧ ratio p n u ≤ 1 := by
      refine ⟨?_, ?_⟩
      · (by_cases hn : n = 0; rw [ratio, if_pos hn]; assumption; rw [ratio, if_neg hn]; have hn' := lt_of_le_of_ne (hp.trans h) (Ne.symm hn); exact div_nonneg hp hn'.le)
      · (by_cases hn : n = 0; rw [ratio, if_pos hn]; assumption; rw [ratio, if_neg hn]; have hn' := lt_of_le_of_ne (hp.trans h) (Ne.symm hn); exact (div_le_iff₀ hn').mpr (by simpa using h))

theorem unpooledDecrease : ratio 2 2 (1/2) > ratio 0 2 1 := by norm_num [ratio]

/-- One clipped interpolation segment between successive fitted isotonic knots. For `l = r` the weight is `0` by Mathlib's
convention. -/
def weight (l r x : ℝ) := min 1 (max 0 ((x-l)/(r-l)))
def segment (l r a b x : ℝ) := a + weight l r x * (b-a)

theorem weightRange (l r x : ℝ) : 0 ≤ weight l r x ∧ weight l r x ≤ 1 := by
  refine ⟨?_, ?_⟩
  · simp [weight]
  · simp [weight]

theorem weightOrder (l r x y : ℝ) (hr : l < r) (h : x ≤ y) :
    weight l r x ≤ weight l r y := by exact min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right h l) (sub_nonneg.mpr hr.le)))

theorem segmentOrder (l r a b x y : ℝ) (hr : l < r) (hab : a ≤ b) (h : x ≤ y) :
    segment l r a b x ≤ segment l r a b y := by exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (weightOrder l r x y hr h) (sub_nonneg.mpr hab))

theorem segmentRange (l r a b x : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    0 ≤ segment l r a b x ∧ segment l r a b x ≤ 1 := by
      refine ⟨?_, ?_⟩
      · (obtain ⟨h₁,h₂⟩ := weightRange l r x; unfold segment; nlinarith)
      · (obtain ⟨h₁,h₂⟩ := weightRange l r x; unfold segment; nlinarith)

theorem clipLeft (l r a b x : ℝ) (hr : l < r) (h : x ≤ l) :
    segment l r a b x = a := by simp [segment, weight, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hr.le))]

theorem clipRight (l r a b x : ℝ) (hr : l < r) (h : r ≤ x) :
    segment l r a b x = b := by
      have e : 1 ≤ (x-l)/(r-l) := (one_le_div (sub_pos.mpr hr)).mpr (by linarith)
      rw [segment, weight, min_eq_left (le_max_of_le_right e)]
      ring

theorem flatFit (l r a x : ℝ) : segment l r a a x = a := by
  simp only [XAlgoAudit.Calibration.segment]
  ring1

end XAlgoAudit.Calibration

namespace XAlgoAudit.Buckets

def due (now done width : ℕ) := done+1 ≤ now/width
def batch (index size : ℕ) := index/size
def emitted (n : ℤ) := if 0 < n then n else 0
def retained (n : ℤ) := if 0 < n then 0 else n

theorem dueAtBoundary (now done width : ℕ) (hw : 0 < width) :
    due now done width ↔ (done+1)*width ≤ now := by
      constructor
      · intro h
        (simp only [due, Nat.le_div_iff_mul_le hw] at *; assumption)
      · intro h
        (simp only [due, Nat.le_div_iff_mul_le hw] at *; assumption)

theorem delayedTick : due 3500 0 1000 ∧ 3500 / (1000 : ℕ) = 3 ∧ ¬due 3500 3 1000 := by
  refine ⟨?_, ?_⟩
  · norm_num [due]
  · refine ⟨?_, ?_⟩
    · rfl
    · intro h
      contradiction

theorem batchMembership (i n k : ℕ) (hn : 0 < n) :
    batch i n = k ↔ k*n ≤ i ∧ i < (k+1)*n := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · subst h
          (simp only [batch, ← Nat.le_div_iff_mul_le hn] at *; omega)
        · subst h
          (simp only [batch, ← Nat.div_lt_iff_lt_mul hn] at *; omega)
      · intro h
        obtain ⟨ha, hb⟩ := h
        (have e := Nat.le_div_iff_mul_le (x := k) (y := i) hn; have f := Nat.div_lt_iff_lt_mul hn (x := i) (y := k+1); unfold batch at *; omega)

theorem localAccounting (x : ℤ) : emitted x + retained x = x := by grind [XAlgoAudit.Buckets.emitted, XAlgoAudit.Buckets.retained]

theorem twoFlushes (x y : ℤ) :
    emitted x + emitted (retained x+y) + retained (retained x+y) = x+y := by grind [XAlgoAudit.Buckets.emitted, XAlgoAudit.Buckets.retained]

theorem signedCarry : emitted (-3) + emitted (retained (-3)+5) = 2 := by rfl

theorem wrappedCounter : (9223372036854775807 : Int64) + 1 = -9223372036854775808 := by rfl

def extrema (old : ℤ × ℤ) (x : ℤ) := (max old.1 x, min old.2 x)
def reset : ℤ × ℤ := (0,0)

theorem positiveReset (x : ℤ) (h : 0 < x) : (extrema reset x).2 < x := by simp_all [XAlgoAudit.Buckets.extrema, XAlgoAudit.Buckets.reset]

theorem negativeReset (x : ℤ) (h : x < 0) : x < (extrema reset x).1 := by simp_all [XAlgoAudit.Buckets.extrema, XAlgoAudit.Buckets.reset]

theorem successiveStats : extrema (extrema reset 7) 9 = (9,0) ∧
    extrema (extrema reset (-7)) (-9) = (0,-9) := by
      refine ⟨?_, ?_⟩
      · refine Prod.ext ?_ ?_ <;> rfl
      · refine Prod.ext ?_ ?_ <;> rfl

end XAlgoAudit.Buckets

namespace XAlgoAudit.Calibration

def neighbors (g : Finset ℝ) (x l r : ℝ) : Prop :=
  l ∈ g ∧ r ∈ g ∧ l < x ∧ x < r ∧
  (∀ a ∈ g, a < x → a ≤ l) ∧ (∀ b ∈ g, x < b → r ≤ b)

theorem tiedNeighbors (x : ℝ) (hl : 0 < x) (hr : x < 1) :
    neighbors {0,x,1} x 0 1 := by simp [neighbors] at *; grind

theorem uniqueNeighbors (g : Finset ℝ) (x a b c d : ℝ)
    (h : neighbors g x a b) (h' : neighbors g x c d) : a = c ∧ b = d := by
      refine ⟨?_, ?_⟩
      · simp [neighbors] at *; grind
      · simp [neighbors] at *; grind

/-- Targets for (1/4,1), (1/2,0), (3/4,0) on the grid 0,1/2,1. -/
def fitLoss (a b c : ℝ) := (a-1)^2 + (b-1/3)^2 + c^2

theorem pooledOptimal (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    fitLoss (4/9) (4/9) (4/9) + (a-4/9)^2 + (b-4/9)^2 + (c-4/9)^2 ≤ fitLoss a b c := by
      unfold fitLoss
      linarith

theorem pooledUnique (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (h : fitLoss a b c ≤ fitLoss (4/9) (4/9) (4/9)) :
    a = 4/9 ∧ b = 4/9 ∧ c = 4/9 := by
      refine ⟨?_, ?_⟩
      · (apply sub_eq_zero.mp; apply sq_eq_zero_iff.mp; linarith [pooledOptimal a b c hab hbc, sq_nonneg (a-4/9), sq_nonneg (b-4/9), sq_nonneg (c-4/9)])
      · refine ⟨?_, ?_⟩
        · (apply sub_eq_zero.mp; apply sq_eq_zero_iff.mp; linarith [pooledOptimal a b c hab hbc, sq_nonneg (a-4/9), sq_nonneg (b-4/9), sq_nonneg (c-4/9)])
        · (apply sub_eq_zero.mp; apply sq_eq_zero_iff.mp; linarith [pooledOptimal a b c hab hbc, sq_nonneg (a-4/9), sq_nonneg (b-4/9), sq_nonneg (c-4/9)])

end XAlgoAudit.Calibration
