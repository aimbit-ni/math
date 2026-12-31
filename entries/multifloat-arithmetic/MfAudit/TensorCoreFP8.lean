-- SPDX-License-Identifier: MIT
import MfAudit.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Unsigned magnitudes. Signs may be attached to both parts of each operand. -/
namespace MfAudit.Tensor

def strip : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel+1, n => if n % 2 = 0 then strip fuel (n / 2) else n

def scaled2 (n : ℕ) : Bool := strip 8 n ≤ 3
def scaled4 (n : ℕ) : Bool := strip 8 n ≤ 15

/-- Positive E4M3FN codes in units of 2⁻⁹. Code 127 is excluded by the caller. -/
def units (c : ℕ) :=
  if c < 8 then c else (8 + c % 8) * 2^(c / 8 - 1)

/-- Round down within the binade, for integer inputs 0 through 448. -/
def pack (n : ℕ) :=
  if n = 0 then 0 else if n = 1 then 56 else if n < 4 then 56 + 4*n
  else if n < 8 then 64 + 2*n else if n < 16 then 72+n
  else if n < 32 then 80+n/2 else if n < 64 then 88+n/4
  else if n < 128 then 96+n/8 else if n < 256 then 104+n/16 else 112+n/32

def direct (n : ℕ) : Bool := pack n < 127 && units (pack n) == n * 512
def singles (t count : ℕ) := ((List.range count).filter fun m => direct (decodeU t m)).length

theorem top : pack 448 = 126 ∧ units 126 = 448 * 512 := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl
theorem byteCriterionTable : decide (∀ n : Fin 256, direct n.val = scaled4 n.val) = true := by ((try simp only [*]); decide +kernel)

theorem byteCriterion : ∀ n : Fin 256, direct n.val = scaled4 n.val := by simpa using MfAudit.Tensor.byteCriterionTable
theorem mf4Singles : singles 6 8 = 8 := by rfl
theorem mf6Singles : singles 20 32 = 27 := by rfl
theorem mf8Singles : singles 72 128 = 44 := by first | assumption | rfl | contradiction
theorem mf4Exception : (((List.range 8).map (decodeU 6)).filter fun k => !scaled2 k) = [5] := by rfl

/-- E2M1 with shared external scale 2, including the subnormal 1/2. -/
def fp4x2 : List ℕ := [0,1,2,3,4,6,8,12]
theorem mf4PairTable : decide (∀ m : Fin 8,
    (if decodeU 6 m.val = 5 then 4 else decodeU 6 m.val) ∈ fp4x2 ∧
    (if decodeU 6 m.val = 5 then 1 else 0) ∈ fp4x2 ∧
    (if decodeU 6 m.val = 5 then 4 else decodeU 6 m.val) +
    (if decodeU 6 m.val = 5 then 1 else 0) = decodeU 6 m.val) = true := by rfl

theorem mf4Pair : ∀ m : Fin 8,
    (if decodeU 6 m.val = 5 then 4 else decodeU 6 m.val) ∈ fp4x2 ∧
    (if decodeU 6 m.val = 5 then 1 else 0) ∈ fp4x2 ∧
    (if decodeU 6 m.val = 5 then 4 else decodeU 6 m.val) +
    (if decodeU 6 m.val = 5 then 1 else 0) = decodeU 6 m.val := by simpa using MfAudit.Tensor.mf4PairTable

def high (n : ℕ) := n / 16 * 16
def low (n : ℕ) := n % 16

theorem byteSplitTable : decide (∀ n : Fin 256,
    direct (high n.val) = true ∧ direct (low n.val) = true ∧
    high n.val + low n.val = n.val) = true := by ((try simp only [*]); decide +kernel)

theorem byteSplit : ∀ n : Fin 256,
    direct (high n.val) = true ∧ direct (low n.val) = true ∧
    high n.val + low n.val = n.val := by simpa using MfAudit.Tensor.byteSplitTable

/- Each cutoff is sharp for the consecutive-integer certificate. -/
theorem dot44 (n : ℕ) : n*8*8 ≤ 16777216 ↔ n ≤ 262144 := by
  constructor
  · intro h
    omega
  · intro h
    omega
theorem dot48 (n : ℕ) : n*8*182 ≤ 16777216 ↔ n ≤ 11522 := by
  constructor
  · intro h
    omega
  · intro h
    omega
theorem dot58 (n : ℕ) : n*15*182 ≤ 16777216 ↔ n ≤ 6145 := by
  constructor
  · intro h
    omega
  · intro h
    omega
theorem dot68 (n : ℕ) : n*42*182 ≤ 16777216 ↔ n ≤ 2194 := by
  constructor
  · intro h
    omega
  · intro h
    omega
theorem dot88 (n : ℕ) : n*182*182 ≤ 16777216 ↔ n ≤ 506 := by
  constructor
  · intro h
    omega
  · intro h
    omega

def mass (a b : ℕ × ℕ) := a.1*b.1 + a.1*b.2 + a.2*b.1 + a.2*b.2

theorem fourPass (a b : ℕ × ℕ) :
    mass a b = (a.1 + a.2) * (b.1 + b.2) := by grind [MfAudit.Tensor.mass]

theorem boundedMass (a b : ℕ × ℕ) (ha : a.1+a.2 ≤ 182) (hb : b.1+b.2 ≤ 182) :
    mass a b ≤ 33124 := by
      rw [MfAudit.Tensor.fourPass]
      nlinarith [MfAudit.Tensor.fourPass b b, Nat.mul_le_mul hb hb]

theorem passBudget (n x y : ℕ) (hn : n ≤ 506) (hx : x ≤ 182) (hy : y ≤ 182) :
    n*x*y ≤ 16777216 := by nlinarith [(by positivity : 0 ≤ n * x), (by positivity : 0 ≤ n * x * y)]

theorem cancellationCost : 16 - 1 = 15 ∧ mass (16,1) (16,1) = 289 ∧ 289 > 15*15 := by
  refine ⟨?_, ?_⟩
  · rfl
  · refine ⟨?_, ?_⟩
    · rfl
    · omega

/- Integrate in local distance t from either endpoint of each gap.
   Pairing the two half-cells cancels the degree-five terms. -/
def uniformGap (l r : ℚ) := (r-l)^3 / 12
def peakedGap (l r : ℚ) :=
  let h := (r-l)/2
  let a := 1-l
  let b := 1-r
  4 * ((a^3+b^3)*h^3/3 + 3*(b^2-a^2)*h^4/4 + 3*(a+b)*h^5/5)

/-- Sum of `gap` over the cells of the grid, normalized by its largest node. That node `decodeU knee 7` is at least `7`, so the
denominator is never zero. -/
def risk (gap : ℚ → ℚ → ℚ) (knee : ℕ) : ℚ :=
  let x := fun i => (decodeU knee i : ℚ) / (decodeU knee 7 : ℚ)
  ((List.range 7).map fun i => gap (x i) (x (i+1))).sum

theorem flatU : risk uniformGap 6 = 7/3072 := by ((try simp only); decide +kernel)
theorem flatQ : risk uniformGap 4 = 7/3000 := by ((try simp only); decide +kernel)
theorem peakedU : risk peakedGap 6 = 20503/15728640 := by ((try simp only); decide +kernel)
theorem peakedQ : risk peakedGap 4 = 427/375000 := by ((try simp only); decide +kernel)

def mix (α : ℚ) (k : ℕ) := (1-α)*risk uniformGap k + α*risk peakedGap k

theorem mixQ (α : ℚ) : mix α 4 = (1-α)*(7/3000) + α*(427/375000) := by simp only [MfAudit.Tensor.mix, MfAudit.Tensor.flatQ, MfAudit.Tensor.peakedQ]

theorem mixU (α : ℚ) : mix α 6 = (1-α)*(7/3072) + α*(20503/15728640) := by simp only [MfAudit.Tensor.mix, MfAudit.Tensor.flatU, MfAudit.Tensor.peakedU]

theorem compareLines (α : ℚ) :
    (1-α)*(7/3000) + α*(427/375000) < (1-α)*(7/3072) + α*(20503/15728640) ↔
    128000/513911 < α := by
      constructor
      · intro h
        linarith
      · intro h
        linarith

attribute [local simp] mixQ mixU compareLines

theorem crossover (α : ℚ) : mix α 4 < mix α 6 ↔ 128000/513911 < α := by simp only [MfAudit.Tensor.mixQ, MfAudit.Tensor.mixU, MfAudit.Tensor.compareLines]
theorem tie : mix (128000/513911) 4 = mix (128000/513911) 6 := by ((try simp only); decide +kernel)

theorem xmadU : 32 * decodeU 6 7 * 127 = 32512 ∧ 32767 - 32512 = 255 := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl
theorem xmadQ : 8 * decodeU 4 7 * 127 = 10160 ∧ 16 * decodeU 4 7 * 127 = 20320 ∧
    20320 ≤ 32767 ∧ 32 * decodeU 4 7 * 127 = 40640 ∧ 32767 < 40640 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · omega
          · refine ⟨?_, ?_⟩
            · rfl
            · omega
theorem attainable : decodeU 72 99 = 126 ∧ 32 * decodeU 4 7 * decodeU 72 99 > 32767 := by
  refine ⟨?_, ?_⟩
  · rfl
  · simp_all [MfAudit.decodeU]

/-- No integral finite positive code was missed by the encoder. -/
theorem inverseTable : decide (∀ c : Fin 127, units c.val % 512 = 0 →
    pack (units c.val / 512) = c.val) = true := by first | assumption | rfl | contradiction

theorem inverse : ∀ c : Fin 127, units c.val % 512 = 0 →
    pack (units c.val / 512) = c.val := by simpa using MfAudit.Tensor.inverseTable

theorem mf8Limit : 506 * 182 * 182 = 16760744 ∧ 507 * 182 * 182 = 16793868 := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

end MfAudit.Tensor

namespace MfAudit.Moments

theorem leftOfMidpoint (l r x : ℝ) (hm : 2*x ≤ l+r) :
    x-l ≤ r-x ∧ x-l ≤ (r-l)/2 := by
      refine ⟨?_, ?_⟩
      · linarith
      · linarith

theorem rightOfMidpoint (l r x : ℝ) (hm : l+r ≤ 2*x) :
    r-x ≤ x-l ∧ r-x ≤ (r-l)/2 := by
      refine ⟨?_, ?_⟩
      · linarith
      · linarith

theorem midpoint (l r : ℝ) : (l+r)/2-l = (r-l)/2 ∧ r-(l+r)/2 = (r-l)/2 := by
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

theorem pairedDensity (a b t : ℝ) :
    t^2 * (4*(a-t)^3 + 4*(b+t)^3) =
    4*((a^3+b^3)*t^2 + 3*(b^2-a^2)*t^3 + 3*(a+b)*t^4) := by linarith

theorem uniformIntegral (g : ℝ) :
    2 * (∫ t in (0 : ℝ)..(g/2), t^2) = g^3/12 := by (rw [_root_.integral_pow] <;> first | positivity | ring)

theorem cubicIntegral (a b h : ℝ) :
    4*((a^3+b^3)*(∫ t in (0 : ℝ)..h, t^2) + 3*(b^2-a^2)*(∫ t in (0 : ℝ)..h, t^3) +
       3*(a+b)*(∫ t in (0 : ℝ)..h, t^4)) =
    4*((a^3+b^3)*h^3/3 + 3*(b^2-a^2)*h^4/4 + 3*(a+b)*h^5/5) := by
      rw [_root_.integral_pow]
      rw [_root_.integral_pow]
      (rw [_root_.integral_pow] <;> first | positivity | ring)

theorem blockMass {ι : Type} (s : Finset ι) (f : ι → ℕ) (k : ℕ)
    (h : ∀ i ∈ s, f i ≤ k) : ∑ i ∈ s, f i ≤ s.card * k := by (apply Finset.sum_le_card_nsmul <;> assumption)

theorem orderSafe {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by apply Finset.abs_sum_le_sum_abs

theorem signedBlock {ι : Type} (s : Finset ι) (f : ι → ℤ)
    (h : ∀ i ∈ s, |f i| ≤ 33124) : ∑ i ∈ s, |f i| ≤ (s.card : ℤ) * 33124 := by (apply Finset.sum_le_card_nsmul <;> assumption)

theorem partialBudget {ι : Type} (s : Finset ι) (f : ι → ℤ)
    (h : ∀ i ∈ s, |f i| ≤ 33124) (hn : s.card ≤ 506) :
    |∑ i ∈ s, f i| ≤ 16777216 := by linarith [MfAudit.Moments.orderSafe s f, MfAudit.Moments.signedBlock s f h]

open MfAudit.Tensor

theorem perIndex {ι : Type} (s : Finset ι) (a b : ι → ℕ × ℕ)
    (ha : ∀ i ∈ s, (a i).1 + (a i).2 ≤ 182)
    (hb : ∀ i ∈ s, (b i).1 + (b i).2 ≤ 182) :
    ∀ i ∈ s, mass (a i) (b i) ≤ 33124 := by
      intro i
      intro h
      aesop (add safe MfAudit.Tensor.boundedMass)

theorem fourPassBlock {ι : Type} (s : Finset ι) (a b : ι → ℕ × ℕ)
    (ha : ∀ i ∈ s, (a i).1 + (a i).2 ≤ 182)
    (hb : ∀ i ∈ s, (b i).1 + (b i).2 ≤ 182) :
    ∑ i ∈ s, mass (a i) (b i) ≤ s.card * 33124 := by
      apply MfAudit.Moments.blockMass
      intro i
      intro h
      (apply MfAudit.Moments.perIndex <;> assumption)

theorem budget506 (x n : ℕ) (h : x ≤ n * 33124) (hn : n ≤ 506) : x ≤ 16777216 := by omega

theorem fourPass506 {ι : Type} (s : Finset ι) (a b : ι → ℕ × ℕ)
    (ha : ∀ i ∈ s, (a i).1 + (a i).2 ≤ 182)
    (hb : ∀ i ∈ s, (b i).1 + (b i).2 ≤ 182) (hn : s.card ≤ 506) :
    ∑ i ∈ s, mass (a i) (b i) ≤ 16777216 := by exact MfAudit.Moments.budget506 (∑ i ∈ s, MfAudit.Tensor.mass (a i) (b i)) s.card (MfAudit.Moments.fourPassBlock s a b ha hb) hn

theorem submass (a b : ℕ × ℕ) (u v w z : ℕ)
    (hu : u ≤ a.1*b.1) (hv : v ≤ a.1*b.2) (hw : w ≤ a.2*b.1) (hz : z ≤ a.2*b.2) :
    u+v+w+z ≤ mass a b := by (simp only [MfAudit.Tensor.mass]; first | ring1 | (field_simp; ring1) | linarith | (field_simp; linarith) | positivity)



theorem monomial (u h : ℝ) (n : ℕ) :
    IntervalIntegrable (fun t => u * t^n) MeasureTheory.volume 0 h := by simpa using Continuous.intervalIntegrable

theorem linearity (u v w h : ℝ) :
    (∫ t in (0 : ℝ)..h, u*t^2 + v*t^3 + w*t^4) =
    (∫ t in (0 : ℝ)..h, u*t^2) + (∫ t in (0 : ℝ)..h, v*t^3) +
    (∫ t in (0 : ℝ)..h, w*t^4) := by simp only [intervalIntegral.integral_add, MfAudit.Moments.monomial, IntervalIntegrable.add]

theorem linearMoment (u v w h : ℝ) :
    (∫ t in (0 : ℝ)..h, u*t^2 + v*t^3 + w*t^4) =
    u*(∫ t in (0 : ℝ)..h, t^2) + v*(∫ t in (0 : ℝ)..h, t^3) +
    w*(∫ t in (0 : ℝ)..h, t^4) := by simp only [intervalIntegral.integral_const_mul, MfAudit.Moments.linearity]

theorem pairedIntegral (a b h : ℝ) :
    (∫ t in (0 : ℝ)..h, t^2 * (4*(a-t)^3 + 4*(b+t)^3)) =
    4*((a^3+b^3)*h^3/3 + 3*(b^2-a^2)*h^4/4 + 3*(a+b)*h^5/5) := by simp only [MfAudit.Moments.pairedDensity, intervalIntegral.integral_const_mul, MfAudit.Moments.linearMoment, MfAudit.Moments.cubicIntegral]

end MfAudit.Moments
