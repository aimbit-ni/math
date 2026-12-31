-- SPDX-License-Identifier: MIT
import XAlgoAudit.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Exact real arithmetic on snapshots with unique user keys. The arithmetic step
assumes the distributed-mass aggregate is present, even when its value is zero. -/
noncomputable section
namespace XAlgoAudit.Cred

structure User where
  nearZero : Bool
  blue : Bool
  gray : Bool
  gold : Bool
  org : Bool
  affiliate : Bool

def initial (_ : User) : ℝ := 1
def premium (u : User) := u.blue || u.gray || u.gold || u.org || u.affiliate
def ticket (u : User) : ℝ := if !u.nearZero && premium u then 1 else 0
def warm (fresh : ℝ) (prior : Option ℝ) := prior.getD fresh
def normalized (x total : ℝ) := if 0 < total then x / total else 0
def blend (b u e : ℝ) := (1-b)*u + b*e
/-- Share `count / total` of the prior score. It is `0` for `total = 0` by Mathlib's convention. -/
def engagement (prior count total : ℝ) := prior * count / total

theorem uniformStart (u : User) (n : ℝ) (h : 0 < n) :
    normalized (initial u) n * n = 1 := by
      cases u
      simp only [XAlgoAudit.Cred.normalized, XAlgoAudit.Cred.initial] at *
      grind

theorem noTicket (u : User) (h : u.nearZero = true) : ticket u = 0 := by
  cases u
  simp only [XAlgoAudit.Cred.ticket] at *
  grind

theorem orgTicket (u : User) (h : u.nearZero = false) (ho : u.org = true) :
    ticket u = 1 := by
      cases u
      simp only [XAlgoAudit.Cred.ticket, XAlgoAudit.Cred.premium] at *
      grind

theorem warmExample :
    normalized (warm (1/2) (some 1)) (warm (1/2) (some 1) + warm (1/2) none) = 2/3 := by
      simp only [XAlgoAudit.Cred.normalized, XAlgoAudit.Cred.warm]
      norm_num

theorem deadTotal (x t : ℝ) (h : t ≤ 0) : normalized x t = 0 := by simp_all [XAlgoAudit.Cred.normalized]

theorem partitionEngagement (m a b : ℝ) (h : 0 < a+b) :
    engagement m a (a+b) + engagement m b (a+b) = m := by
      try simp only [XAlgoAudit.Cred.engagement]
      field_simp


theorem blendPartition (b u v e f : ℝ) (hu : u+v=1) (he : e+f=1) :
    blend b u e + blend b v f = 1 := by grind [XAlgoAudit.Cred.blend]

theorem noUniform (e b : ℝ) (h : 0 < b) :
    normalized (blend b 0 e) (blend b 0 1) = e := by grind [XAlgoAudit.Cred.normalized, XAlgoAudit.Cred.blend]

theorem emptyEndpoint (u : ℝ) :
    normalized (blend 1 u 0) (blend 1 1 0) = 0 := by simp_all [XAlgoAudit.Cred.normalized, XAlgoAudit.Cred.blend]

/-- Count a repeated destination once per occurrence in the neighbour list. -/
def share (m : ℝ) (degree : ℕ) :=
  if degree = 0 then 0 else m / degree

theorem rowBudget (m : ℝ) (n : ℕ) (h : n ≠ 0) :
    (n : ℝ) * share m n = m := by
      simp [share, h]
      field_simp

theorem duplicateDestination : 2 * share 1 3 - share 1 2 = 1/6 := by grind [XAlgoAudit.Cred.share]

def jump (a d : ℝ) := a + (1-d)*(1-a)
def update (a d incoming p : ℝ) := incoming*(1-a) + p*jump a d
def budget (a d p : ℝ) := update a d d p

section Graph
variable {Ω : Type*} [Fintype Ω]

def incoming (neighbors : Ω → List Ω) [DecidableEq Ω] (m : Ω → ℝ) (j : Ω) : ℝ :=
  ∑ i, ((neighbors i).count j : ℝ) * share (m i) (neighbors i).length

def step (a : ℝ) (p flow : Ω → ℝ) (i : Ω) :=
  update a (∑ j, flow j) (flow i) (p i)

def propagate [DecidableEq Ω] (edges : Ω → List Ω) (a : ℝ) (p m : Ω → ℝ) :=
  step a p (incoming edges m)

def iterates [DecidableEq Ω] (edges : Ω → List Ω) (a : ℝ) (p m : Ω → ℝ) (n : ℕ) :=
  (propagate edges a p)^[n] m

theorem stepTotal (a : ℝ) (p f : Ω → ℝ) :
    ∑ i, step a p f i = budget a (∑ i, f i) (∑ i, p i) := by simp only [step, budget, update, Finset.sum_add_distrib, ← Finset.sum_mul]

theorem graphConservation [DecidableEq Ω] (edges : Ω → List Ω) (a : ℝ)
    (p m : Ω → ℝ) (hp : ∑ i, p i = 1) :
    ∑ i, propagate edges a p m i = 1 := by
      unfold propagate
      rw [stepTotal, hp]
      unfold budget update jump
      ring

theorem iterationConservation [DecidableEq Ω] (edges : Ω → List Ω) (a : ℝ)
    (p m : Ω → ℝ) (hp : ∑ i, p i = 1) (n : ℕ) :
    ∑ i, iterates edges a p m (n+1) i = 1 := by
      unfold iterates
      rw [Function.iterate_succ_apply']
      apply graphConservation
      assumption
end Graph

theorem lossIdentity (a d p : ℝ) : 1 - budget a d p = (1-p)*(1-(1-a)*d) := by norm_num [budget, blend, update, jump]; ring

theorem defaultLossFloor (d p : ℝ) (hd : d ≤ 1) (hp : p ≤ 1) :
    (1-p)/5 ≤ 1 - budget (1/5) d p := by
      rw [XAlgoAudit.Cred.lossIdentity (1 / 5) d p]

      exact le_of_eq_of_le (show (1 - p) / 5 = (1 - p) * (1 - (1 - 1 / 5) * 1) from by ring) (mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left hd (by positivity)) 1) (by positivity))

theorem partialSupport (d : ℝ) (hd : d ≤ 1) :
    budget (1/5) d (1/2) ≤ 9/10 := by
      simp only [budget, update]
      simp only [XAlgoAudit.Cred.jump]
      linarith

theorem jumpBounds (a d : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    a ≤ jump a d ∧ jump a d ≤ 1 := by
      have unit : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, ha'⟩
      unfold jump
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr unit.2))
      · nlinarith [mul_nonneg hd (sub_nonneg.mpr unit.2)]

theorem recoveredSink (a p : ℝ) : update a 0 0 p = p := by
  simp only [XAlgoAudit.Cred.update]
  simp only [XAlgoAudit.Cred.jump]
  ring1

theorem vanishedTeleport (a d : ℝ) : budget a d 0 = (1-a)*d := by
  simp [XAlgoAudit.Cred.budget]
  simp only [XAlgoAudit.Cred.update]
  ring1

theorem outsideExample :
    budget (1/5) (1/2) (blend (1/2) 1 0) = 7/10 := by norm_num [budget, blend, update, jump]

theorem secondLeak : budget (1/5) (7/10) (1/2) = 39/50 := by norm_num [budget, blend, update, jump]

theorem invalidJump : update 2 1 1 0 = -1 ∧ update 2 1 0 1 = 2 := by
  refine ⟨?_, ?_⟩
  · (simp only [XAlgoAudit.Cred.update]; ring1)
  · norm_num [update, jump]

theorem dilution (m d p : ℝ) (h : 0 < m) :
    update (1/5) d (m/2) p < update (1/5) d m p := by grind [XAlgoAudit.Cred.update]

/-- Two users, only the first sends, to the second. Teleport to the first. -/
def pairStep (x : ℝ) := update (1/5) x 0 1

theorem pairSecond (x : ℝ) : 1 - pairStep x = update (1/5) x x 0 := by
  simp [XAlgoAudit.Cred.pairStep, XAlgoAudit.Cred.update, _root_.mul_sub]
  simp only [XAlgoAudit.Cred.jump]
  ring1

theorem pairOscillation (x : ℝ) : pairStep x - 5/9 = -(4/5)*(x - 5/9) := by norm_num [pairStep, update, jump]; ring

theorem pairFixed (x : ℝ) : pairStep x = x ↔ x = 5/9 := by
  constructor
  · intro h
    have fact1 : 1 - pairStep x = update (1 / 5) x x 0 := by apply XAlgoAudit.Cred.pairSecond
    grind [XAlgoAudit.Cred.pairStep, XAlgoAudit.Cred.update, XAlgoAudit.Cred.pairSecond, XAlgoAudit.Cred.dilution, XAlgoAudit.Cred.warmExample, XAlgoAudit.Cred.duplicateDestination, XAlgoAudit.Cred.invalidJump, XAlgoAudit.Cred.uniformStart, XAlgoAudit.Cred.iterationConservation, XAlgoAudit.Cred.graphConservation]
  · intro h
    subst h
    norm_num [pairStep, update, jump]

theorem pairTwoRounds : pairStep (pairStep (1/2)) = 13/25 := by norm_num [pairStep, update, jump]

def again (diff threshold : ℝ) (i limit : ℤ) := diff > threshold ∧ i + 1 < limit

theorem lastRound (d t : ℝ) (limit : ℤ) : ¬again d t (limit-1) limit := by
  intro h
  (
    have h_2 := h.right
  )
  omega

theorem diffBoundary (t : ℝ) (i n : ℤ) : ¬again t t i n := by
  intro h
  have h_1 := h.left
  have h_2 := h.right
  norm_num at *

def clipPercent (r : ℝ) := min (max r 0) 100
def score (m : ℝ) := clipPercent (if m ≤ 0 then 0 else 826/5 + 707/100 * Real.log m)

theorem scoreRange (m : ℝ) : 0 ≤ score m ∧ score m ≤ 100 := by
  refine ⟨?_, ?_⟩
  · norm_num [score, clipPercent, le_min_iff, le_max_iff, min_le_iff, max_le_iff]
  · norm_num [score, clipPercent, le_min_iff, le_max_iff, min_le_iff, max_le_iff]

theorem unitSaturation : score 1 = 100 := by
  simp only [XAlgoAudit.Cred.score]
  norm_num at *
  grind [XAlgoAudit.Cred.clipPercent]

theorem belowZero (m : ℝ) (h : m ≤ 0) : score m = 0 := by norm_num [score, clipPercent, h]

theorem positiveOrder (x y : ℝ) (hx : 0 < x) (h : x ≤ y) : score x ≤ score y := by
  simp only [score, clipPercent, if_neg (not_le.mpr hx), if_neg (not_le.mpr (hx.trans_le h))]
  apply min_le_min_right
  apply max_le_max_right
  linarith [Real.log_le_log hx h]

theorem scoreCut (m t : ℝ) (hm : 0 < m) (ht : 0 < t) (hu : t ≤ 100) :
    t ≤ score m ↔ (100*t-16520)/707 ≤ Real.log m := by
      constructor
      · intro h
        (simp only [score, clipPercent, if_neg (not_le.mpr hm), le_min_iff, le_max_iff, hu, not_le.mpr ht, or_false, and_true] at *; linarith)
      · intro h
        (simp only [score, clipPercent, if_neg (not_le.mpr hm), le_min_iff, le_max_iff, hu, not_le.mpr ht, or_false, and_true] at *; linarith)

structure Metrics where
  rows : ℕ
  mass : ℝ
  vit : ℕ
  high : ℕ

def relative (c p : ℕ) (δ : ℝ) : Prop :=
  if p = 0 then c = 0 else |(c : ℝ) / p - 1| ≤ δ

def gates (now : Metrics) (prev : Option Metrics) (lo hi dr dv : ℝ) : Prop :=
  lo ≤ now.mass ∧ now.mass ≤ hi ∧
  ∀ old, prev = some old → relative now.rows old.rows dr ∧ relative now.vit old.vit dv

def defaults (now : Metrics) (prev : Option Metrics) :=
  gates now prev (99/100) (201/200) (1/20) (1/20)

theorem baselineZero (c : ℕ) (d : ℝ) : relative c 0 d ↔ c = 0 := by
  constructor
  · intro h
    assumption
  · intro h
    subst h
    first | assumption | rfl

theorem exactBoundary : relative 21 20 (1/20) ∧ relative 19 20 (1/20) := by
  refine ⟨?_, ?_⟩
  · norm_num [initial, normalized, warm, blend, share, budget, update, jump, pairStep, relative, gates, defaults, score, clipPercent, abs_of_nonneg, abs_of_nonpos]
  · norm_num [initial, normalized, warm, blend, share, budget, update, jump, pairStep, relative, gates, defaults, score, clipPercent, abs_of_nonneg, abs_of_nonpos]

theorem firstSnapshot (m : Metrics) :
    defaults m none ↔ 99/100 ≤ m.mass ∧ m.mass ≤ 201/200 := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · simp_all [relative, defaults, gates]
        · simp_all [relative, defaults, gates]
      · intro h
        obtain ⟨ha, hb⟩ := h
        simp_all [relative, defaults, gates]

theorem rejectedLoss (n v k : ℕ) (prev : Option Metrics) :
    ¬defaults ⟨n, budget (1/5) (1/2) (1/2), v, k⟩ prev := by
      intro h
      (
        have h_4 := fun old a => (h.right.right old a).right
      )
      simp_all [budget, update, jump, relative, defaults, gates]; linarith

theorem zeroTransition (n k : ℕ) : ¬defaults ⟨n,1,1,k⟩ (some ⟨n,1,0,0⟩) := by
  intro h
  (
    have h_2 := h.right.left
  )
  simp_all [relative, defaults, gates]

theorem exactAcceptance : defaults ⟨21,1,19,0⟩ (some ⟨20,1,20,0⟩) := by norm_num [initial, normalized, warm, blend, share, budget, update, jump, pairStep, relative, gates, defaults, score, clipPercent, abs_of_nonneg, abs_of_nonpos]

end XAlgoAudit.Cred

namespace XAlgoAudit.Cred
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem countedDegree (row : List Ω) :
    ∑ j : Ω, (row.count j : ℝ) = (row.length : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      refine Eq.trans ?_ (List.sum_toFinset_count_eq_length row)
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      exact List.count_eq_zero_of_not_mem (by simpa using hj)

theorem distributedTotal (edges : Ω → List Ω) (m : Ω → ℝ) :
    ∑ j, incoming edges m j = ∑ i, if (edges i).length = 0 then 0 else m i := by
      unfold incoming
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, countedDegree]
      by_cases hi : (edges i).length = 0
      rw [if_pos hi, hi]
      simp
      rw [if_neg hi, rowBudget _ _ hi]

def dangling (edges : Ω → List Ω) (m : Ω → ℝ) :=
  ∑ i, if (edges i).length = 0 then m i else 0

theorem flowPartition (edges : Ω → List Ω) (m : Ω → ℝ) :
    (∑ j, incoming edges m j) + dangling edges m = ∑ i, m i := by
      rw [distributedTotal, dangling, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp

theorem sinkLoss (edges : Ω → List Ω) (m p : Ω → ℝ) (a : ℝ) (hm : ∑ i, m i = 1) :
    1 - (∑ i, propagate edges a p m i) =
      (1 - ∑ i, p i) * (a + (1-a)*dangling edges m) := by
        unfold propagate
        rw [stepTotal, lossIdentity]
        have e := flowPartition edges m
        rw [hm] at e
        rw [show ∑ j, incoming edges m j = 1 - dangling edges m by linarith]
        ring

/-- Two keys, first user follows the second. Half the teleport blend remains on graph. -/
def oneLink (i : Bool) : List Bool := if i then [] else [true]
def halfSupport (i : Bool) : ℝ := if i then 0 else 1/2

theorem graphLeak :
    (∑ i, propagate oneLink (1/5) halfSupport (fun _ => 1/2) i) = 7/10 := by
      unfold propagate
      rw [stepTotal, distributedTotal]
      norm_num [Fintype.sum_bool, oneLink, halfSupport, budget, update, jump]

theorem fullOrder (x y : ℝ) (h : x ≤ y) : score x ≤ score y := by
  by_cases hx : x ≤ 0
  rw [belowZero x hx]
  exact (scoreRange y).1
  exact positiveOrder x y (lt_of_not_ge hx) h

end XAlgoAudit.Cred
