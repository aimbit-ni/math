-- SPDX-License-Identifier: MIT
import MfAudit.Basic
import MfAudit.Spec
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MfAudit.Kernel

/- A doubled input rounded up retains all comparisons to integer midpoints.
For x ≥ 0 let u = ceil(2x). The two integer rounds use u/2 and (u+1)/4.
Neither pass rounds the result of the other pass. -/
def kneeRound (u : ℕ) : ℕ :=
  min 32767 (if u/2 > 17408 then (u+1)/4 + 8704 else u/2)

def edge (j : ℕ) := decodeU 17408 j + decodeU 17408 (j+1)

theorem integerCuts (u j : ℕ) :
    (j < u/2 ↔ 2*j+1 < u) ∧ (j < (u+1)/4 ↔ 4*j+2 < u) := by
      refine ⟨?_, ?_⟩
      · constructor
        · intro h
          omega
        · intro h
          omega
      · constructor
        · intro h
          omega
        · intro h
          omega

attribute [local grind] decodeU edge kneeRound
lemma lowEdge (j : ℕ) (h : j < 17408) : edge j = 2*j+1 := by grind [MfAudit.Kernel.edge]
lemma highEdge (j : ℕ) (h : 17408 ≤ j) : edge j = 4*j-34814 := by grind [MfAudit.Kernel.edge]
attribute [local grind =] lowEdge highEdge
lemma firstBand (u : ℕ) (h : u/2 ≤ 17408) : kneeRound u = u/2 := by grind
lemma secondBand (u : ℕ) (h : u/2 > 17408) : 17408 ≤ kneeRound u := by grind [MfAudit.Kernel.edge]
local grind_pattern firstBand => kneeRound u
local grind_pattern secondBand => kneeRound u
lemma lowCut (u j : ℕ) (h : j < 17408) : j < kneeRound u ↔ 2*j+1 < u := by
  constructor
  · intro h1
    grind
  · intro h1
    grind
attribute [local simp] lowCut lowEdge
lemma belowCut (u j : ℕ) (h : j < 17408) : j < kneeRound u ↔ edge j < u := by
  constructor
  · intro h1
    grind [MfAudit.Kernel.edge]
  · intro h1
    grind
lemma aboveCut (u j : ℕ) (h : 17408 ≤ j) (hj : j < 32767) :
    j < kneeRound u ↔ edge j < u := by
      constructor
      · intro h1
        grind [MfAudit.Kernel.edge]
      · intro h1
        grind [MfAudit.Kernel.edge]
attribute [local grind =] belowCut aboveCut

local grind_pattern belowCut => kneeRound u, edge j
local grind_pattern aboveCut => kneeRound u, edge j
lemma cutByBand (u j : ℕ) (hj : j < 32767)
    (a : j < 17408 → (j < kneeRound u ↔ edge j < u))
    (b : 17408 ≤ j → (j < kneeRound u ↔ edge j < u)) :
    j < kneeRound u ↔ edge j < u := by
      constructor
      · intro h
        omega
      · intro h
        omega
lemma cutEquality (u j : ℕ) (hj : j < 32767) :
    (edge j < u) = (j < kneeRound u) := by simp_all [MfAudit.Kernel.aboveCut, MfAudit.Kernel.cutByBand]
lemma cutReverse (u j : ℕ) (hj : j < 32767) :
    edge j < u ↔ j < kneeRound u := by
      constructor
      · intro h
        rw [← MfAudit.Kernel.cutEquality]
        · linarith [MfAudit.Kernel.cutEquality j j hj]
        · linarith [MfAudit.Kernel.cutEquality j j hj]
      · intro h
        rw [MfAudit.Kernel.cutEquality]
        · linarith [MfAudit.Kernel.cutEquality j j hj]
        · linarith [MfAudit.Kernel.cutEquality j j hj]
attribute [local simp] cutReverse
theorem kneeCut (u j : ℕ) (hj : j < 32767) :
    j < kneeRound u ↔ edge j < u := by
      constructor
      · intro h
        aesop (add safe MfAudit.Kernel.cutReverse)
      · intro h
        aesop (add safe MfAudit.Kernel.cutReverse)

/-- Single-step RN-TZ is specified at every adjacent-node midpoint.
Equality stays on the lower side. There is no cut beyond the last node. -/
def nearest (x : ℚ) (m : ℕ) : Prop :=
  m ≤ 32767 ∧ ∀ j : ℕ, j < 32767 → (j < m ↔ (edge j : ℚ) < 2*x)

def round16 (x : ℚ) := kneeRound ⌈2*x⌉₊

attribute [local grind =] kneeCut
local grind_pattern kneeCut => kneeRound u, edge j
attribute [local grind] round16 nearest
lemma ceilCut (x : ℚ) (j : ℕ) : j < ⌈2*x⌉₊ ↔ (j : ℚ) < 2*x := by
  constructor
  · intro h
    exact Nat.lt_ceil.mp (Nat.lt_ceil.mp (Nat.lt_ceil.mp (Nat.lt_ceil.mpr (Nat.lt_ceil.mpr h))))
  · intro h
    (rw [Nat.lt_ceil] <;> assumption)
attribute [local grind =] ceilCut
lemma roundBound (x : ℚ) : round16 x ≤ 32767 := by grind [MfAudit.Kernel.round16]
attribute [local simp] kneeCut ceilCut
local grind_pattern ceilCut => ⌈2*x⌉₊, (j : ℚ)
lemma exactMidpoint (x : ℚ) (j : ℕ) (h : j < 32767) :
    ((edge j : ℚ) < 2*x) = (j < round16 x) := by grind (splits := 4) (ematch := 3)
section ReverseComparison
local grind_pattern exactMidpoint => edge j, round16 x
lemma cutForward (x : ℚ) (j : ℕ) (h : j < 32767) (hj : j < round16 x) :
    (edge j : ℚ) < 2*x := by (rw [MfAudit.Kernel.exactMidpoint] <;> assumption)
lemma cutBackward (x : ℚ) (j : ℕ) (h : j < 32767) (he : (edge j : ℚ) < 2*x) :
    j < round16 x := by grind (splits := 4) (ematch := 3)
attribute [local grind →] cutForward cutBackward
lemma roundCut (x : ℚ) (j : ℕ) (h : j < 32767) :
    j < round16 x ↔ (edge j : ℚ) < 2*x := by
      constructor
      · intro h1
        (apply MfAudit.Kernel.cutForward <;> assumption)
      · intro h1
        (apply MfAudit.Kernel.cutBackward <;> assumption)
end ReverseComparison
lemma rationalEdge (x : ℚ) (j : ℕ) (h : j < 32767) :
    (edge j : ℚ) < 2*x ↔ j < round16 x := by
      constructor
      · intro h1
        rw [← MfAudit.Kernel.exactMidpoint]
        · linarith [MfAudit.Kernel.exactMidpoint x j h]
        · linarith [MfAudit.Kernel.exactMidpoint x j h]
      · intro h1
        rw [MfAudit.Kernel.exactMidpoint]
        · linarith [MfAudit.Kernel.exactMidpoint x j h]
        · linarith [MfAudit.Kernel.exactMidpoint x j h]
attribute [local grind =] roundCut
attribute [local grind .] roundBound
theorem nearest16 (x : ℚ) : nearest x (round16 x) := by grind [MfAudit.Kernel.round16]

lemma saturated : round16 50000 = 32767 := by ((try simp only); decide +kernel)
attribute [local simp] saturated
@[local simp] lemma ex1 : round16 (34817/2) = 17408 := by ((try simp only); decide +kernel)
@[local simp] lemma ex2 : round16 (69635/4) = 17408 := by ((try simp only); decide +kernel)
@[local simp] lemma ex3 : round16 17409 = 17408 := by ((try simp only); decide +kernel)
@[local simp] lemma ex4 : round16 (34819/2) = 17409 := by ((try simp only); decide +kernel)
theorem kneeExamples :
    round16 (34817/2) = 17408 ∧ round16 (69635/4) = 17408 ∧
    round16 17409 = 17408 ∧ round16 (34819/2) = 17409 ∧ round16 50000 = 32767 := by
      refine ⟨?_, ?_⟩
      · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · refine ⟨?_, ?_⟩
          · norm_num
          · refine ⟨?_, ?_⟩
            · norm_num
            · norm_num

def magic (mu : ℕ) := (2^25 + mu - 1) / mu

lemma div8 (a : ℕ) (ha : a < 2097152) : a * 4194304 / 33554432 = a / 8 := by omega
lemma div9 (a : ℕ) (ha : a < 2097152) : a * 3728271 / 33554432 = a / 9 := by omega
lemma div10 (a : ℕ) (ha : a < 2097152) : a * 3355444 / 33554432 = a / 10 := by omega
lemma div11 (a : ℕ) (ha : a < 2097152) : a * 3050403 / 33554432 = a / 11 := by omega
lemma div12 (a : ℕ) (ha : a < 2097152) : a * 2796203 / 33554432 = a / 12 := by omega
lemma div13 (a : ℕ) (ha : a < 2097152) : a * 2581111 / 33554432 = a / 13 := by omega
lemma div14 (a : ℕ) (ha : a < 2097152) : a * 2396746 / 33554432 = a / 14 := by omega
lemma div15 (a : ℕ) (ha : a < 2097152) : a * 2236963 / 33554432 = a / 15 := by omega

lemma fixed8 (a : ℕ) (ha : a < 2^21) : a * magic 8 / 2^25 = a / 8 := by (apply MfAudit.Kernel.div8 <;> assumption)
lemma fixed9 (a : ℕ) (ha : a < 2^21) : a * magic 9 / 2^25 = a / 9 := by (apply MfAudit.Kernel.div9 <;> assumption)
lemma fixed10 (a : ℕ) (ha : a < 2^21) : a * magic 10 / 2^25 = a / 10 := by (apply MfAudit.Kernel.div10 <;> assumption)
lemma fixed11 (a : ℕ) (ha : a < 2^21) : a * magic 11 / 2^25 = a / 11 := by (apply MfAudit.Kernel.div11 <;> assumption)
lemma fixed12 (a : ℕ) (ha : a < 2^21) : a * magic 12 / 2^25 = a / 12 := by (apply MfAudit.Kernel.div12 <;> assumption)
lemma fixed13 (a : ℕ) (ha : a < 2^21) : a * magic 13 / 2^25 = a / 13 := by (apply MfAudit.Kernel.div13 <;> assumption)
lemma fixed14 (a : ℕ) (ha : a < 2^21) : a * magic 14 / 2^25 = a / 14 := by (apply MfAudit.Kernel.div14 <;> assumption)
lemma fixed15 (a : ℕ) (ha : a < 2^21) : a * magic 15 / 2^25 = a / 15 := by (apply MfAudit.Kernel.div15 <;> assumption)
attribute [local grind =] fixed8 fixed9 fixed10 fixed11 fixed12 fixed13 fixed14 fixed15
lemma mantissas (mu : ℕ) (hl : 8 ≤ mu) (hu : mu ≤ 15) :
    mu = 8 ∨ mu = 9 ∨ mu = 10 ∨ mu = 11 ∨ mu = 12 ∨ mu = 13 ∨ mu = 14 ∨ mu = 15 := by omega
local grind_pattern mantissas => magic mu

lemma pair8 (a mu : ℕ) (ha : a < 2^21) (hl : 8 ≤ mu) (hu : mu ≤ 9) :
    a * magic mu / 2^25 = a / mu := by (simp only [pow_succ] at *; grind)
lemma pair10 (a mu : ℕ) (ha : a < 2^21) (hl : 10 ≤ mu) (hu : mu ≤ 11) :
    a * magic mu / 2^25 = a / mu := by (simp only [pow_succ] at *; grind)
lemma pair12 (a mu : ℕ) (ha : a < 2^21) (hl : 12 ≤ mu) (hu : mu ≤ 13) :
    a * magic mu / 2^25 = a / mu := by (simp only [pow_succ] at *; grind)
lemma pair14 (a mu : ℕ) (ha : a < 2^21) (hl : 14 ≤ mu) (hu : mu ≤ 15) :
    a * magic mu / 2^25 = a / mu := by (simp only [pow_succ] at *; grind)
attribute [local grind =] pair8 pair10 pair12 pair14
local grind_pattern pair8 => magic mu, a / mu
local grind_pattern pair10 => magic mu, a / mu
local grind_pattern pair12 => magic mu, a / mu
local grind_pattern pair14 => magic mu, a / mu
lemma upperFour (a mu : ℕ) (ha : a < 2^21) (hl : 12 ≤ mu) (hu : mu ≤ 15) :
    a * magic mu / 2^25 = a / mu := by (simp only [pow_succ] at *; grind)
local grind_pattern upperFour => magic mu, a / mu
theorem barrett (a mu : ℕ) (ha : a < 2^21) (hl : 8 ≤ mu) (hu : mu ≤ 15) :
    a * magic mu / 2^25 = a / mu := by (simp only [pow_succ] at *; grind)

/-- t is the signed difference 2*r1 - mu. Cross multiplication by
the positive denominator reduces the strict half test to t*d + 2*low > 0. -/
def up (t : ℤ) (s low : ℕ) : Prop :=
  0 < t ∨ (t = 0 ∧ low ≠ 0) ∨ (t = -1 ∧ 0 < s ∧ 2^(s-1) < low)

theorem noCarry (t : ℤ) (d low : ℕ) (hl : low < d) (ht : t ≤ -2) :
    t*d + 2*(low : ℤ) ≤ 0 := by nlinarith

section FractionAlgebra
lemma carryPos (t : ℤ) (d low : ℕ) (hl : low < d) (ht : 0 < t) :
    0 < t*d + 2*(low : ℤ) := by nlinarith
local grind_pattern carryPos => t*(d : ℤ) + 2*(low : ℤ)
local grind_pattern noCarry => t*(d : ℤ) + 2*(low : ℤ)
lemma possibleCarry (t : ℤ) (d low : ℕ) (hl : low < d)
    (h : 0 < t*d + 2*(low : ℤ)) : -1 ≤ t := by nlinarith
lemma carryZero (t : ℤ) (d low : ℕ) (ht : t = 0)
    (h : 0 < t*d + 2*(low : ℤ)) : low ≠ 0 := by
      intro h1
      subst ht
      subst h1
      omega
lemma carryOdd (t : ℤ) (d low : ℕ) (ht : t = -1)
    (h : 0 < t*d + 2*(low : ℤ)) : d < 2*low := by
      subst ht
      omega
attribute [local grind →] possibleCarry carryZero carryOdd
lemma residueCases (t : ℤ) (d low : ℕ) (hl : low < d)
    (h : 0 < t*d + 2*(low : ℤ)) :
    0 < t ∨ (t = 0 ∧ low ≠ 0) ∨ (t = -1 ∧ d < 2*low) := by
      have hb : -1 ≤ t := by nlinarith
      grind [MfAudit.Kernel.carryOdd, MfAudit.Kernel.carryZero, MfAudit.Kernel.possibleCarry, MfAudit.Kernel.carryPos, MfAudit.Kernel.noCarry, MfAudit.Kernel.div8, MfAudit.Kernel.div9, MfAudit.Kernel.div10]
lemma halfCore (t : ℤ) (d low : ℕ) (hl : low < d) :
    0 < t*d + 2*(low : ℤ) ↔ 0 < t ∨ (t = 0 ∧ low ≠ 0) ∨ (t = -1 ∧ d < 2*low) := by
      constructor
      · intro h
        (apply MfAudit.Kernel.residueCases <;> assumption)
      · intro h
        grind (splits := 4) (ematch := 3)

lemma twoSucc (k : ℕ) : 2^(k+1) = 2*2^k := by exact Nat.pow_succ'
attribute [local grind =] twoSucc
lemma powStep (s : ℕ) (hs : 0 < s) : 2^s = 2*2^(s-1) := by grind [_root_.pow_succ', _root_.mul_pow_sub_one, _root_.pow_add, Nat.pow_two, _root_.pow_zero, Nat.pow_sub_mul_pow, _root_.pow_succ, Nat.pow_pred_mul, _root_.sq, Nat.mul_pow, _root_.mul_pow, _root_.pow_two, _root_.pow_one, _root_.mul_assoc, Nat.two_pow_pred_mul_two, _root_.mul_one]
local grind_pattern powStep => (2 : ℕ)^(s-1)
lemma halfPow (s low : ℕ) (hl : low < 2^s) :
    2^s < 2*low ↔ 0 < s ∧ 2^(s-1) < low := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · grind (splits := 4) (ematch := 3)
        · grind (splits := 4) (ematch := 3)
      · intro h
        obtain ⟨ha, hb⟩ := h
        grind (splits := 4) (ematch := 3)

attribute [local grind =] halfCore halfPow
attribute [local simp] halfCore halfPow
lemma castPow (s : ℕ) : (2 : ℤ)^s = ((2^s : ℕ) : ℤ) := by rfl
attribute [local grind] up
local grind_pattern halfCore => t*(d : ℤ) + 2*(low : ℤ)
local grind_pattern halfPow => (2 : ℕ)^(s-1), 2*low
lemma powerResidue (t : ℤ) (s low : ℕ) (hl : low < 2^s) :
    0 < t*2^s + 2*(low : ℤ) ↔
      0 < t ∨ (t = 0 ∧ low ≠ 0) ∨ (t = -1 ∧ 2^s < 2*low) := by (apply MfAudit.Kernel.halfCore <;> assumption)
lemma residueEquality (t : ℤ) (s low : ℕ) (hl : low < 2^s) :
    up t s low = (0 < t ∨ (t = 0 ∧ low ≠ 0) ∨ (t = -1 ∧ 2^s < 2*low)) := by (rw [MfAudit.Kernel.halfPow] <;> solve_by_elim (maxDepth := 3))
lemma upSpec (t : ℤ) (s low : ℕ) (hl : low < 2^s) :
    up t s low ↔ 0 < t ∨ (t = 0 ∧ low ≠ 0) ∨ (t = -1 ∧ 2^s < 2*low) := by
      constructor
      · intro h
        aesop (add safe Iff.of_eq)
      · intro h
        aesop (add safe Iff.of_eq)
local grind_pattern powerResidue => up t s low
local grind_pattern upSpec => up t s low
attribute [local simp] powerResidue upSpec
lemma upEquality (t : ℤ) (s low : ℕ) (hl : low < 2^s) :
    (0 < t*((2^s : ℕ) : ℤ) + 2*(low : ℤ)) = up t s low := by norm_num [*]
lemma asNatPow (t : ℤ) (s low : ℕ) (hl : low < 2^s) :
    0 < t*((2^s : ℕ) : ℤ) + 2*(low : ℤ) ↔ up t s low := by
      constructor
      · intro h
        aesop (add safe Iff.of_eq)
      · intro h
        aesop (add safe Iff.of_eq)
theorem halfTest (t : ℤ) (s low : ℕ) (hl : low < 2^s) :
    0 < t*2^s + 2*(low : ℤ) ↔ up t s low := by (apply MfAudit.Kernel.asNatPow <;> assumption)

lemma outerDiv (r mu d low : ℚ) (hm : 0 < mu) :
    (r + low/d)/mu > 1/2 ↔ (1/2)*mu < r+low/d := by exact Rat.lt_div_iff ‹_›
lemma innerDiv (r mu d low : ℚ) (hd : 0 < d) :
    (1/2)*mu - r < low/d ↔ ((1/2)*mu-r)*d < low := by exact Rat.lt_div_iff ‹_›
lemma moveR (r mu d low : ℚ) :
    (1/2)*mu < r+low/d ↔ (1/2)*mu-r < low/d := by
      constructor
      · intro h
        linarith
      · intro h
        linarith
lemma collect (r mu d low : ℚ) :
    ((1/2)*mu-r)*d < low ↔ 0 < (2*r-mu)*d + 2*low := by
      constructor
      · intro h
        linarith
      · intro h
        linarith
attribute [local simp] outerDiv innerDiv moveR collect
local grind_pattern outerDiv => (r + low/d)/mu
local grind_pattern innerDiv => low/d, (1/2 : ℚ)*mu - r
local grind_pattern moveR => r+low/d, (1/2 : ℚ)*mu
local grind_pattern collect => ((1/2 : ℚ)*mu-r)*d, ((1/2 : ℚ)*mu-r)*d < low
lemma fracRat (r mu d low : ℚ) (hm : 0 < mu) (hd : 0 < d) :
    (r + low/d)/mu > 1/2 ↔ 0 < (2*r-mu)*d + 2*low := by
      constructor
      · intro h
        grind (splits := 4) (ematch := 3)
      · intro h
        norm_num [*]
lemma fracCast (r mu s low : ℕ) :
    (0 < (2*(r : ℚ) - mu)*2^s + 2*(low : ℚ)) ↔
      0 < (2*(r : ℤ) - mu)*2^s + 2*(low : ℤ) := by
        constructor
        · intro h
          norm_cast at *
        · intro h
          norm_cast at *
attribute [local simp] fracRat fracCast
local grind_pattern fracRat => (r+low/d)/mu
local grind_pattern fracCast => (2*(r : ℚ) - mu)*2^s + 2*(low : ℚ)
lemma positiveMu (mu : ℕ) (h : 0 < mu) : 0 < (mu : ℚ) := by positivity
lemma positiveD (s : ℕ) : 0 < (2 : ℚ)^s := by norm_num
local grind_pattern positiveMu => (mu : ℚ)
local grind_pattern positiveD => (2 : ℚ)^s
lemma fracPow (r mu s low : ℕ) (hm : 0 < mu) :
    ((r : ℚ) + (low : ℚ) / 2^s) / mu > 1/2 ↔
      0 < (2*(r : ℚ) - mu)*2^s + 2*(low : ℚ) := by
        constructor
        · intro h
          grind (splits := 4) (ematch := 3)
        · intro h
          norm_num [*]
attribute [local grind =] fracPow
local grind_pattern fracPow => ((r : ℚ) + (low : ℚ) / 2^s) / mu
lemma fractionEquality (r mu s low : ℕ) (hm : 0 < mu) :
    (((r : ℚ) + (low : ℚ) / 2^s) / mu > 1/2) =
      (0 < (2*(r : ℤ) - mu)*2^s + 2*(low : ℤ)) := by norm_num [*]
lemma fracClear (r mu s low : ℕ) (hm : 0 < mu) :
    ((r : ℚ) + (low : ℚ) / 2^s) / mu > 1/2 ↔
      0 < (2*(r : ℤ) - mu)*2^s + 2*(low : ℤ) := by
        constructor
        · intro h
          grind (splits := 4) (ematch := 3)
        · intro h
          (rw [MfAudit.Kernel.fractionEquality] <;> positivity)
attribute [local grind =] fracClear halfTest
attribute [local simp] fracClear halfTest
local grind_pattern fracClear => ((r : ℚ) + (low : ℚ) / 2^s) / mu
local grind_pattern halfTest => up t s low
local grind_pattern fractionEquality => ((r : ℚ) + (low : ℚ) / 2^s) / mu
local grind_pattern upEquality => up t s low
lemma flagInt (t : ℤ) (s low : ℕ) (hl : low < 2^s) :
    (0 < t*2^s + 2*(low : ℤ)) = up t s low := by (apply MfAudit.Kernel.upEquality <;> assumption)
local grind_pattern flagInt => up t s low
lemma flagEquality (r mu s low : ℕ) (hl : low < 2^s) (hm : 0 < mu) :
    (((r : ℚ) + (low : ℚ) / 2^s) / mu > 1/2) = up (2*(r : ℤ) - mu) s low := by
      rw [MfAudit.Kernel.fractionEquality]
      · (apply MfAudit.Kernel.flagInt <;> assumption)
      · linarith [MfAudit.Kernel.fractionEquality low mu low low hm]
end FractionAlgebra
local grind_pattern flagEquality => up (2*(r : ℤ) - mu) s low
local grind_pattern flagEquality => ((r : ℚ) + (low : ℚ) / 2^s) / mu
attribute [local grind =] flagEquality
attribute [local simp] flagEquality
lemma roundUp (r mu s low : ℕ) (hl : low < 2^s) (hm : 0 < mu)
    (h : ((r : ℚ) + (low : ℚ) / 2^s) / mu > 1/2) : up (2*(r : ℤ) - mu) s low := by (rw [← MfAudit.Kernel.flagEquality] <;> assumption)
lemma roundDown (r mu s low : ℕ) (hl : low < 2^s) (hm : 0 < mu)
    (h : up (2*(r : ℤ) - mu) s low) : ((r : ℚ) + (low : ℚ) / 2^s) / mu > 1/2 := by (rw [MfAudit.Kernel.flagEquality] <;> assumption)
attribute [local grind →] roundUp roundDown
theorem fractionTest (r mu s low : ℕ) (hl : low < 2^s) (hm : 0 < mu) :
    ((r : ℚ) + (low : ℚ) / 2^s) / mu > 1/2 ↔ up (2*(r : ℤ) - mu) s low := by
      constructor
      · intro h
        (apply MfAudit.Kernel.roundUp <;> assumption)
      · intro h
        (apply MfAudit.Kernel.roundDown <;> assumption)

/-- Exact byte specification on the integer demand C = ceil(P * 2^(E+3)).
Every insufficient byte forces the answer to at least its successor. -/
def limit (c : ℕ) := (8 + c%8) * 48126 * 2^(c/8)

def need (C : ℕ) := Nat.findGreatest (fun i => limit (i-1) < C) 127

theorem needMono (C D : ℕ) (h : C ≤ D) : need C ≤ need D := by
  apply Nat.findGreatest_mono
  · intro n
    intro h1
    omega
  · simpa using Nat.findGreatest_mono

theorem byteBound (C : ℕ) : need C ≤ 127 := by apply Nat.findGreatest_le

lemma lowerByte (C i : ℕ) (hi : i ≤ 127) (h : limit (i-1) < C) : i ≤ need C := by exact Nat.le_findGreatest ‹_› ‹_›
lemma mustRaise (C i : ℕ) (hi : i < 127) (h : limit i < C) : i+1 ≤ need C := by (apply MfAudit.Kernel.lowerByte <;> assumption)
local grind_pattern mustRaise => need C, limit i

theorem noClip (C : ℕ) (h : need C < 127) : C ≤ limit (need C) := by grind

def scaleByte (P : ℕ) (E : ℤ) := need ⌈(P : ℚ) * 2^(E+3)⌉₊

lemma peakMono (P P' : ℕ) (E : ℤ) (h : P ≤ P') :
    (P : ℚ) * 2^(E+3) ≤ (P' : ℚ) * 2^(E+3) := by
      apply _root_.mul_le_mul_of_nonneg_right
      · aesop (add safe _root_.mul_le_mul_of_nonneg_right)
      · exact Rat.zpow_nonneg (Nat.cast_nonneg 2)
lemma demandMono (P P' : ℕ) (E : ℤ) (h : P ≤ P') :
    ⌈(P : ℚ) * 2^(E+3)⌉₊ ≤ ⌈(P' : ℚ) * 2^(E+3)⌉₊ := by exact Nat.ceil_le_ceil (MfAudit.Kernel.peakMono P P' E h)
theorem scaleMono (P P' : ℕ) (E : ℤ) (h : P ≤ P') : scaleByte P E ≤ scaleByte P' E := by
  apply MfAudit.Kernel.needMono
  (apply MfAudit.Kernel.demandMono <;> assumption)

lemma fitsCeil (x : ℚ) (h : need ⌈x⌉₊ < 127) : x ≤ (limit (need ⌈x⌉₊) : ℚ) := by exact Nat.le_of_ceil_le (MfAudit.Kernel.noClip ⌈x⌉₊ h)
theorem peakFits (P : ℕ) (E : ℤ) (h : scaleByte P E < 127) :
    (P : ℚ) * 2^(E+3) ≤ (limit (scaleByte P E) : ℚ) := by (apply MfAudit.Kernel.fitsCeil <;> assumption)

/-- The arithmetic path after extracting the bit length, including both switches. -/
def choose (C : ℕ) (gt mu : Bool) : ℕ :=
  let e := C.log2 + 1 - 20
  let top := 15 * 48126 * 2^e
  let x := if (if gt then top ≤ C else top < C) then e+1 else e
  let q := (C + (2^x-1)) / 2^x
  let k := if mu then q / 48126 else (q + 48125) / 48126
  if x > 15 then 127 else 8*x + (k-8)

theorem mutateGT :
    choose 721890 false false = 7 ∧ choose 721890 true false = 8 ∧
    limit 7 = 721890 ∧ limit 8 = 770016 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · rfl
          · rfl

theorem mutateMu :
    choose 385009 false false = 1 ∧ choose 385009 false true = 0 ∧
    limit 0 = 385008 ∧ limit 1 = 433134 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · rfl
          · rfl

def merge16 (d0 d1 : ℤ) := ((d0 + 2*d1 + 32768) % 65536) - 32768

theorem mutateD16 :
    32*8*91 = (23296 : ℤ) ∧ 2*23296 > (32767 : ℤ) ∧
    merge16 0 (32*8*91) = -18944 ∧ (32*8*127 : ℤ) < 32768 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · omega
        · refine ⟨?_, ?_⟩
          · rfl
          · omega

def plane0 (k : ℤ) := if k > 127 ∨ k < -127 then 0 else k
def plane1 (k : ℤ) := if k > 127 ∨ k < -127 then k/2 else 0

def act (sign : Bool) (m : ℕ) : ℤ := if sign then -(decodeU 72 m : ℤ) else decodeU 72 m

attribute [local grind] act plane0 plane1
theorem splitExact (sign : Bool) (m : ℕ) (hm : m < 128) :
    let k := act sign m
    plane0 k + 2*plane1 k = k ∧ -127 ≤ plane0 k ∧ plane0 k ≤ 127 ∧
    -91 ≤ plane1 k ∧ plane1 k ≤ 91 := by
      intro k
      refine ⟨?_, ?_⟩
      · (dsimp +zetaDelta only at *; first | rfl | assumption | omega | grind)
      · refine ⟨?_, ?_⟩
        · (dsimp +zetaDelta only at *; first | rfl | assumption | omega | grind)
        · refine ⟨?_, ?_⟩
          · (dsimp +zetaDelta only at *; first | rfl | assumption | omega | grind)
          · refine ⟨?_, ?_⟩
            · (dsimp +zetaDelta only at *; first | rfl | assumption | omega | grind)
            · (dsimp +zetaDelta only at *; first | rfl | assumption | omega | grind)

theorem splitUnique (k a b : ℤ) (h : a+2*b = k)
    (small : -127 ≤ k ∧ k ≤ 127 → b = 0) (large : k > 127 ∨ k < -127 → a = 0) :
    a = plane0 k ∧ b = plane1 k := by
      refine ⟨?_, ?_⟩
      · subst h
        grind [MfAudit.Kernel.plane0]
      · subst h
        grind [MfAudit.Kernel.plane1]

theorem swar6 (m : ℕ) (h : m < 32) :
    m+108 < 256 ∧ (m+108 ≥ 128 ↔ m ≥ 20) ∧
    m + (if m+108 ≥ 128 then m+108-128 else 0) = decodeU 20 m := by
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · constructor
          · intro h1
            omega
          · intro h1
            omega
        · grind [MfAudit.decodeU]

/- Static output. In the 0 < s < 64 branch, the quotient and its
increment are uint64_t. The increment precedes the comparison to cap. -/
def shift64 (n s : ℕ) :=
  if n / 2^64 / 2^s ≠ 0 then 2^40 else
  min (2^40) ((n / 2^s + (if n % 2^s > 2^(s-1) then 1 else 0)) % 2^64)

def staticIndex (n s : ℕ) :=
  min 32767 (if shift64 n s > 17408 then shift64 n (s+1) + 8704 else shift64 n s)

/-- Eighteen activation blocks with T values 256, 256, 1 and Q = 1. -/
def witnessAcc := 8 * (16 * 32 * decodeU 20 26 * decodeU 72 100 * 256 * 2^15 +
    256 * 2^14 + 1)
def witnessN := witnessAcc * 16777212

theorem shiftOverflow :
    witnessAcc = 140737521909768 ∧ witnessN = 2^71 - 32 ∧
    witnessN / 2^64 / 2^7 = 0 ∧ witnessN / 128 = 2^64-1 ∧
    witnessN % 128 = 96 ∧ staticIndex witnessN 7 = 0 ∧
    kneeRound ((2*witnessN + 127)/128) = 32767 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · rfl
          · refine ⟨?_, ?_⟩
            · rfl
            · refine ⟨?_, ?_⟩
              · rfl
              · refine ⟨?_, ?_⟩
                · rfl
                · rfl

section ScalePath

/- Direct model of the normal (unmutated) bit-length and two-ceilings path. -/
def estimate (C : ℕ) := C.log2 + 1 - 20
def exponent (C : ℕ) :=
  if 15*48126*2^(estimate C) < C then estimate C + 1 else estimate C
def qCeil (C x : ℕ) := (C + (2^x-1)) / 2^x
def mant (C x : ℕ) := (qCeil C x + 48125) / 48126 - 8
def packScale (C x : ℕ) := if x > 15 then 127 else 8*x + mant C x

section Normalize
def pickExp (gt : Bool) (C e : ℕ) :=
  if (if gt then 15 * 48126 * 2^e ≤ C else 15 * 48126 * 2^e < C) then e+1 else e
def pickK (mu : Bool) (q : ℕ) := if mu then q / 48126 else (q + 48125) / 48126
def pickPack (mu : Bool) (C x : ℕ) :=
  if x > 15 then 127 else 8*x + (pickK mu (qCeil C x)-8)
lemma splitChoice (C : ℕ) (gt mu : Bool) :
    choose C gt mu = pickPack mu C (pickExp gt C (estimate C)) := by rfl
lemma normalExponent (C : ℕ) : pickExp false C (estimate C) = exponent C := by rfl

def assemble (x i : ℕ) := if x > 15 then 127 else 8*x+i
lemma pickCore (C x : ℕ) (mu : Bool) : pickPack mu C x = assemble x (pickK mu (qCeil C x)-8) := by rfl
lemma packCore (C x : ℕ) : packScale C x = assemble x (mant C x) := by rfl
lemma pickIndex (mu : Bool) (q : ℕ) : pickK mu q = (if mu then q / 48126 else (q + 48125) / 48126) := by rfl
lemma mantIndex (C x : ℕ) : mant C x = (qCeil C x + 48125) / 48126 - 8 := by rfl
attribute [local irreducible] pickPack packScale pickK mant choose
attribute [local simp] splitChoice normalExponent pickCore packCore pickIndex mantIndex
theorem normalPath (C : ℕ) : choose C false false = packScale C (exponent C) := by simpa using MfAudit.Kernel.splitChoice

end Normalize
lemma bitUpper (C : ℕ) : C < 2^(C.log2 + 1) := by exact Nat.lt_log2_self
lemma bitLower (C : ℕ) (h : C ≠ 0) : 2^C.log2 ≤ C := by exact Nat.log2_self_le ‹_›
lemma expOrder (i j : ℕ) (h : i ≤ j) : 2^i ≤ 2^j := by (exact Nat.pow_le_pow_right (by omega) (by omega))
local grind_pattern bitUpper => C.log2
local grind_pattern bitLower => C.log2
local grind_pattern expOrder => (2 : ℕ)^i, (2 : ℕ)^j
lemma logOrder (C D : ℕ) (h : C ≤ D) : C.log2 ≤ D.log2 := by grind [MfAudit.Grid.rangeMono, Nat.log2_le_self, MfAudit.Grid.maxima, Nat.log2_zero, MfAudit.Grid.kneeLow, Nat.log2_two, MfAudit.Grid.upperArithmetic, Nat.log2_two_pow, MfAudit.Grid.kneeHigh, Nat.le_log2, MfAudit.Grid.changeAt, Nat.log2_self_le, MfAudit.Grid.uIn, Nat.log2_two_mul, MfAudit.Grid.rowBounds, Nat.log2_def]
local grind_pattern logOrder => C.log2, D.log2
lemma estOrder (C D : ℕ) (h : C ≤ D) : estimate C ≤ estimate D := by grind [MfAudit.Kernel.estimate]
local grind_pattern estOrder => estimate C, estimate D
lemma bumpMono (C D i j : ℕ) (h : C ≤ D) (hij : i ≤ j) :
    (if 721890*2^i < C then i+1 else i) ≤ (if 721890*2^j < D then j+1 else j) := by grind (splits := 4) (ematch := 3)
lemma expMono (C D : ℕ) (h : C ≤ D) : exponent C ≤ exponent D := by
  apply MfAudit.Kernel.bumpMono
  · linarith [MfAudit.Kernel.bumpMono C D C D h h, MfAudit.Kernel.estOrder C D h]
  · (apply MfAudit.Kernel.estOrder <;> assumption)

lemma power20 (i : ℕ) : 2^(i+20) = 1048576 * 2^i := by ring
local grind_pattern power20 => (2 : ℕ)^(i+20)
lemma estBits (C : ℕ) : C.log2 + 1 ≤ estimate C + 20 := by grind [MfAudit.Kernel.estimate]
local grind_pattern estBits => estimate C
lemma estPower (C : ℕ) : 2^(C.log2 + 1) ≤ 2^(estimate C + 20) := by simp only [MfAudit.Kernel.expOrder, MfAudit.Kernel.estBits]
local grind_pattern estPower => estimate C
section EstimateBound
local grind_pattern power20 => (2 : ℕ)^i
lemma estBound (C : ℕ) : C < 1048576 * 2^(estimate C) := by grind [_root_.pow_succ', _root_.mul_pow_sub_one, _root_.pow_add, Nat.pow_two, _root_.pow_zero, Nat.pow_sub_mul_pow, _root_.pow_succ, Nat.pow_pred_mul, _root_.sq, Nat.mul_pow, _root_.mul_pow, _root_.pow_two, _root_.pow_one, _root_.mul_assoc, Nat.two_pow_pred_mul_two, _root_.mul_one]
end EstimateBound
local grind_pattern estBound => estimate C
lemma doublePow (i : ℕ) : 2^(i+1) = 2*2^i := by omega
local grind_pattern doublePow => (2 : ℕ)^(i+1)
lemma bumpBound (C i : ℕ) (h : C < 1048576 * 2^i) :
    C ≤ 721890 * 2^(if 721890 * 2^i < C then i+1 else i) := by grind (splits := 4) (ematch := 3)
lemma rangeBound (C : ℕ) : C ≤ 721890 * 2^(exponent C) := by
  apply MfAudit.Kernel.bumpBound
  apply MfAudit.Kernel.estBound

lemma ceilUpper (C d : ℕ) (hd : 0 < d) (h : C ≤ 721890*d) :
    (C+(d-1))/d ≤ 721890 := by
      rw [Nat.div_le_iff_le_mul]
      · omega
      · aesop (add safe Nat.div_le_iff_le_mul)
lemma qUnder (C i : ℕ) (h : C ≤ 721890*2^i) : qCeil C i ≤ 721890 := by
  apply MfAudit.Kernel.ceilUpper
  · simpa using MfAudit.Kernel.ceilUpper
  · aesop (add safe MfAudit.Kernel.ceilUpper)
lemma qBound (C : ℕ) : qCeil C (exponent C) ≤ 721890 := by simp only [MfAudit.Kernel.qUnder, MfAudit.Kernel.rangeBound]
local grind_pattern qBound => qCeil C (exponent C)
lemma indexUpper (q : ℕ) (h : q ≤ 721890) : (q+48125)/48126 - 8 ≤ 7 := by omega
lemma mantBound (C : ℕ) : mant C (exponent C) ≤ 7 := by
  apply MfAudit.Kernel.indexUpper
  apply MfAudit.Kernel.qBound

lemma qMono (C D x : ℕ) (h : C ≤ D) : qCeil C x ≤ qCeil D x := by
  apply Nat.div_le_div_right
  aesop (add safe Nat.div_le_div_right)
local grind_pattern qMono => qCeil C x, qCeil D x
lemma indexMono (q r : ℕ) (h : q ≤ r) : (q+48125)/48126 - 8 ≤ (r+48125)/48126 - 8 := by omega
lemma mantMono (C D x : ℕ) (h : C ≤ D) : mant C x ≤ mant D x := by
  apply MfAudit.Kernel.indexMono
  (apply MfAudit.Kernel.qMono <;> assumption)

local grind_pattern mantMono => mant C x, mant D x
local grind_pattern expMono => exponent C, exponent D
local grind_pattern mantBound => exponent C
lemma packCompare (i j a b : ℕ) (h : i ≤ j) (ha : a ≤ 7) (he : i = j → a ≤ b) :
    (if i > 15 then 127 else 8*i+a) ≤ (if j > 15 then 127 else 8*j+b) := by grind (splits := 4) (ematch := 3)
section ComparePack
attribute [local irreducible] mant exponent choose
lemma tieMant (C D i j : ℕ) (h : C ≤ D) (he : i = j) : mant C i ≤ mant D j := by
  subst he
  (apply MfAudit.Kernel.mantMono <;> assumption)
local grind_pattern tieMant => mant C i, mant D j
lemma orderAt (C D i j : ℕ) (h : C ≤ D) (hij : i ≤ j) (ha : mant C i ≤ 7) :
    packScale C i ≤ packScale D j := by
      apply MfAudit.Kernel.packCompare
      · aesop (add safe MfAudit.Kernel.packCompare)
      · aesop (add safe MfAudit.Kernel.packCompare)
      · intro h1
        subst h1
        aesop (add safe MfAudit.Kernel.tieMant)
local grind_pattern orderAt => packScale C i, packScale D j
lemma packOrder (C D : ℕ) (h : C ≤ D) :
    packScale C (exponent C) ≤ packScale D (exponent D) := by exact MfAudit.Kernel.orderAt C D (MfAudit.Kernel.exponent C) (MfAudit.Kernel.exponent D) h (MfAudit.Kernel.expMono C D h) (MfAudit.Kernel.mantBound C)

attribute [local simp] normalPath
local grind_pattern normalPath => choose C false false
local grind_pattern packOrder => exponent C, exponent D
theorem chooseMono (C D : ℕ) (h : C ≤ D) : choose C false false ≤ choose D false false := by aesop (add safe MfAudit.Kernel.packOrder)

end ComparePack
lemma ceilStrict (C d : ℕ) (hd : 0 < d) :
    C+(d-1) < d*((C+(d-1))/d + 1) := by (apply Nat.lt_mul_div_succ <;> assumption)
local grind_pattern ceilStrict => (C+(d-1))/d
lemma ceilLower (C d : ℕ) (hd : 0 < d) : C ≤ (C+(d-1))/d * d := by grind (splits := 4) (ematch := 3)
lemma qLower (C x : ℕ) : C ≤ qCeil C x * 2^x := by
  apply MfAudit.Kernel.ceilLower
  simpa using MfAudit.Kernel.ceilLower
lemma indexLower (q : ℕ) : q ≤ (8 + ((q+48125)/48126 - 8))*48126 := by omega
lemma mantLower (C x : ℕ) : qCeil C x ≤ (8 + mant C x) * 48126 := by apply MfAudit.Kernel.indexLower
lemma weighted (C x : ℕ) : qCeil C x * 2^x ≤ (8 + mant C x) * 48126 * 2^x := by simp only [Nat.mul_le_mul_right, MfAudit.Kernel.mantLower]
local grind_pattern qLower => mant C x
local grind_pattern weighted => mant C x
lemma packLimit (i x : ℕ) (hi : i ≤ 7) :
    limit (8*x+i) = (8+i)*48126*2^x := by grind [MfAudit.Kernel.limit]
local grind_pattern packLimit => limit (8*x+i)
lemma cover (C x : ℕ) : C ≤ (8 + mant C x) * 48126 * 2^x := by grind
local grind_pattern cover => mant C x
lemma packed (C x : ℕ) (hs : packScale C x < 127) :
    packScale C x = 8*x + mant C x := by grind [MfAudit.Kernel.packScale, MfAudit.Kernel.mant]
local grind_pattern packed => packScale C x
lemma rawFits (C x : ℕ) (h : mant C x ≤ 7) : C ≤ limit (8*x + mant C x) := by
  rw [MfAudit.Kernel.packLimit]
  · simp only [MfAudit.Kernel.cover]
  · linarith [MfAudit.Kernel.packLimit (MfAudit.Kernel.mant C x) x h, MfAudit.Kernel.cover x x]
local grind_pattern rawFits => mant C x
section PackedIndex
attribute [local irreducible] packScale mant limit
attribute [local simp] packed rawFits
lemma packFits (C x : ℕ) (h : mant C x ≤ 7) (hs : packScale C x < 127) :
    C ≤ limit (packScale C x) := by
      rw [MfAudit.Kernel.packed]
      · (apply MfAudit.Kernel.rawFits <;> assumption)
      · linarith [MfAudit.Kernel.packed C x hs, MfAudit.Kernel.rawFits C x h]
end PackedIndex
local grind_pattern packFits => packScale C x
local grind_pattern normalPath => choose C false false
attribute [local irreducible] choose
local grind_pattern mantBound => packScale C (exponent C)
theorem chooseFits (C : ℕ) (h : choose C false false < 127) :
    C ≤ limit (choose C false false) := by grind
def kernelByte (P : ℕ) (E : ℤ) := choose ⌈(P : ℚ) * 2^(E+3)⌉₊ false false

/-- What `kernelByte` chooses. The function `choose` of this module is an explicit computation, not `Classical.choose`: for the
demand `C = ⌈P * 2 ^ (E + 3)⌉₊` the byte packs the exponent `exponent C` and the mantissa `mant C (exponent C)`, and below the
saturation code `127` its limit covers the demand. -/
theorem kernelByte_spec (P : ℕ) (E : ℤ) :
    kernelByte P E = packScale ⌈(P : ℚ) * 2^(E+3)⌉₊ (exponent ⌈(P : ℚ) * 2^(E+3)⌉₊) ∧
    (kernelByte P E < 127 → ⌈(P : ℚ) * 2^(E+3)⌉₊ ≤ limit (kernelByte P E)) := by exact ⟨normalPath _, chooseFits _⟩

theorem kernelMono (P P' : ℕ) (E : ℤ) (h : P ≤ P') :
    kernelByte P E ≤ kernelByte P' E := by
      apply MfAudit.Kernel.chooseMono
      (apply MfAudit.Kernel.demandMono <;> assumption)

local grind_pattern chooseFits => choose C false false
lemma chooseCeil (x : ℚ) (h : choose ⌈x⌉₊ false false < 127) :
    x ≤ (limit (choose ⌈x⌉₊ false false) : ℚ) := by exact Nat.le_of_ceil_le (MfAudit.Kernel.chooseFits ⌈x⌉₊ h)

theorem kernelNoClip (P : ℕ) (E : ℤ) (h : kernelByte P E < 127) :
    (P : ℚ) * 2^(E+3) ≤ (limit (kernelByte P E) : ℚ) := by (apply MfAudit.Kernel.chooseCeil <;> assumption)
section MutatedExponent
attribute [local irreducible] pickPack packScale pickK mant
attribute [local simp] splitChoice pickCore packCore pickIndex mantIndex
lemma gtPath (C : ℕ) :
    choose C true false = packScale C (pickExp true C (estimate C)) := by simpa using MfAudit.Kernel.splitChoice
end MutatedExponent

lemma gtBump (C i : ℕ) (h : C < 1048576 * 2^i) :
    C ≤ 721890 * 2^(if 721890 * 2^i ≤ C then i+1 else i) := by grind (splits := 4) (ematch := 3)
lemma gtRange (C : ℕ) : C ≤ 721890 * 2^(pickExp true C (estimate C)) := by
  apply MfAudit.Kernel.gtBump
  apply MfAudit.Kernel.estBound
lemma gtQ (C : ℕ) : qCeil C (pickExp true C (estimate C)) ≤ 721890 := by simp only [MfAudit.Kernel.qUnder, MfAudit.Kernel.gtRange]
local grind_pattern gtQ => qCeil C (pickExp true C (estimate C))
lemma gtMant (C : ℕ) : mant C (pickExp true C (estimate C)) ≤ 7 := by
  apply MfAudit.Kernel.indexUpper
  apply MfAudit.Kernel.gtQ
local grind_pattern gtMant => pickExp true C (estimate C)
local grind_pattern gtPath => choose C true false
/-- A_GT can skip a sufficient scale at equality, but cannot cause clipping below 127. -/
theorem gtFits (C : ℕ) (h : choose C true false < 127) :
    C ≤ limit (choose C true false) := by grind

end ScalePath

theorem kernelExamples :
    kernelByte 0 0 = 0 ∧ kernelByte 385009 (-3) = 1 ∧
    kernelByte 721890 (-3) = 7 ∧ kernelByte (2^35) (-3) = 127 := by
      refine ⟨?_, ?_⟩
      · ((try simp only); decide +kernel)
      · refine ⟨?_, ?_⟩
        · ((try simp only); decide +kernel)
        · refine ⟨?_, ?_⟩
          · ((try simp only); decide +kernel)
          · ((try simp only); decide +kernel)
end MfAudit.Kernel

