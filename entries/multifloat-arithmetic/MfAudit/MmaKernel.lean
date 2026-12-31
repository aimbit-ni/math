-- SPDX-License-Identifier: MIT
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Bitwise

namespace MfAudit.Mma

theorem radix128Exact (a : ℤ) :
    let hi := (a + 64) / 128
    let lo := a - 128 * hi
    128 * hi + lo = a ∧ -64 ≤ lo ∧ lo ≤ 63 := by
      intro hi
      intro lo
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · omega
        · omega

theorem radix128BoundsMF4 (a : ℤ) (ha : -2048 ≤ a ∧ a ≤ 2048) :
    -16 ≤ (a + 64) / 128 ∧ (a + 64) / 128 ≤ 16 := by
      refine ⟨?_, ?_⟩
      · obtain ⟨haa, hab⟩ := ha
        omega
      · obtain ⟨haa, hab⟩ := ha
        omega

theorem radix128BoundsMF6 (a : ℤ) (ha : -10752 ≤ a ∧ a ≤ 10752) :
    -84 ≤ (a + 64) / 128 ∧ (a + 64) / 128 ≤ 84 := by
      refine ⟨?_, ?_⟩
      · obtain ⟨haa, hab⟩ := ha
        omega
      · obtain ⟨haa, hab⟩ := ha
        omega

-- A single output dot product, with per-element absolute product bounds.
theorem sumEnvelope (f : ℕ → ℤ) (b : ℤ)
    (h : ∀ i ∈ Finset.range 32, |f i| ≤ b) :
    (∑ i ∈ Finset.range 32, |f i|) ≤ (Finset.range 32).card • b := by (apply Finset.sum_le_card_nsmul <;> assumption)

lemma triangle32 (f : ℕ → ℤ) :
    |∑ i ∈ Finset.range 32, f i| ≤ ∑ i ∈ Finset.range 32, |f i| := by apply Finset.abs_sum_le_sum_abs

lemma card32 (b : ℤ) : (Finset.range 32).card • b = 32 * b := by rfl

theorem dotEnvelope (f : ℕ → ℤ) (b : ℤ)
    (h : ∀ i ∈ Finset.range 32, |f i| ≤ b) :
    |∑ i ∈ Finset.range 32, f i| ≤ 32 * b := by linarith [MfAudit.Mma.triangle32 f, MfAudit.Mma.sumEnvelope f b h, MfAudit.Mma.card32 b]

lemma planeDot (a x : ℕ → ℤ)
    (hp : ∀ i ∈ Finset.range 32, |a i * x i| ≤ 84 * 127) :
    |∑ i ∈ Finset.range 32, a i * x i| ≤ 32 * (84 * 127) := by (apply MfAudit.Mma.dotEnvelope <;> assumption)

lemma combinedDot (w y : ℕ → ℤ) (mu : ℤ)
    (hc : ∀ i ∈ Finset.range 32, |w i * y i * mu| ≤ 10752 * 182 * 15) :
    |∑ i ∈ Finset.range 32, w i * y i * mu| ≤ 32 * (10752 * 182 * 15) := by (apply MfAudit.Mma.dotEnvelope <;> assumption)

-- Operand-level certificates for the two pointwise premises below.
lemma planeProduct (a x : ℤ) (ha : |a| ≤ 84) (hx : |x| ≤ 127) :
    |a*x| ≤ 84*127 := by
      rw [_root_.abs_mul]
      nlinarith [abs_mul x x, abs_nonneg x]

lemma weightedProduct (w y : ℤ) (hw : |w| ≤ 10752) (hy : |y| ≤ 182) :
    |w*y| ≤ 10752*182 := by
      rw [_root_.abs_mul]
      nlinarith [abs_mul y y, abs_nonneg y]

lemma combinedProduct (w y mu : ℤ) (hw : |w| ≤ 10752) (hy : |y| ≤ 182)
    (hm : |mu| ≤ 15) : |w*y*mu| ≤ 10752*182*15 := by
      rw [_root_.abs_mul]
      nlinarith [MfAudit.Mma.weightedProduct w y hw hy, abs_mul mu mu, abs_nonneg mu]

-- Per-plane and recombined products, including mu on the latter.
theorem mmaS32Safe (a x w y : ℕ → ℤ) (mu : ℤ)
    (hp : ∀ i ∈ Finset.range 32, |a i * x i| ≤ 84 * 127)
    (hc : ∀ i ∈ Finset.range 32, |w i * y i * mu| ≤ 10752 * 182 * 15) :
    |∑ i ∈ Finset.range 32, a i * x i| ≤ 341376 ∧ (341376 : ℤ) < 2^31 - 1 ∧
    |∑ i ∈ Finset.range 32, w i * y i * mu| ≤ 939294720 ∧ (939294720 : ℤ) < 2^31 - 1 := by
      refine ⟨?_, ?_⟩
      · (apply MfAudit.Mma.planeDot <;> assumption)
      · refine ⟨?_, ?_⟩
        · simpa using MfAudit.Mma.planeDot
        · refine ⟨?_, ?_⟩
          · (apply MfAudit.Mma.combinedDot <;> assumption)
          · simpa using MfAudit.Mma.planeDot

theorem combinePlanes (hi lo x₀ x₁ mu : ℤ) :
    ((hi * x₀ * 128 + lo * x₀) + 2 * (hi * x₁ * 128 + lo * x₁)) * mu =
      (128 * hi + lo) * (x₀ + 2 * x₁) * mu := by linarith

def bank (r h w : ℕ) := (8 * r + 4 * Nat.xor h ((r / 4) % 2) + w) % 32

lemma xorReduce (h r : ℕ) :
    (h ^^^ (r/4)) % 2^1 = (h % 2^1) ^^^ ((r / 4) % 2^1) := by exact Nat.xor_mod_two_pow

lemma xorParity (h r : ℕ) : (h ^^^ (r/4)) % 2 = (h + r/4) % 2 := by exact Nat.xor_mod_two_eq

lemma xorReduceNat (h r : ℕ) :
    (h ^^^ (r/4)) % 2 = Nat.xor (h%2) ((r/4)%2) := by apply MfAudit.Mma.xorReduce

lemma xorPair (h r : ℕ) :
    Nat.xor (h%2) ((r/4)%2) = (h + r/4)%2 := by
      rw [← MfAudit.Mma.xorParity]
      rw [MfAudit.Mma.xorReduceNat]

lemma xorFirst (h r : ℕ) (hh : h < 2) :
    Nat.xor (h%2) ((r/4)%2) = Nat.xor h ((r/4)%2) := by aesop (add safe Nat.mod_eq_of_lt)

lemma xorHalf (h r : ℕ) (hh : h < 2) :
    Nat.xor h ((r / 4) % 2) = (h + r / 4) % 2 := by
      rw [← MfAudit.Mma.xorPair]
      linarith [MfAudit.Mma.xorPair r r, MfAudit.Mma.xorFirst h r hh]

lemma bankLinear (r h w : ℕ) (hh : h < 2) :
    bank r h w = (8*r + 4*((h + r/4)%2) + w)%32 := by
      rw [← MfAudit.Mma.xorHalf]
      · aesop (add safe MfAudit.Mma.xorHalf)
      · linarith [MfAudit.Mma.xorHalf h w hh]

lemma linearSeparation (q h i j u v : ℕ) (hi : i < 8) (hj : j < 8)
    (hu : u < 4) (hv : v < 4) (hd : i ≠ j ∨ u ≠ v) :
    (8*(8*q+i) + 4*((h + (8*q+i)/4)%2) + u)%32 ≠
    (8*(8*q+j) + 4*((h + (8*q+j)/4)%2) + v)%32 := by
      intro h1
      omega

theorem swizzleBankInjective (q h i j u v : ℕ) (hh : h < 2)
    (hi : i < 8) (hj : j < 8) (hu : u < 4) (hv : v < 4)
    (hd : i ≠ j ∨ u ≠ v) :
    bank (8*q+i) h u ≠ bank (8*q+j) h v := by
      intro h1
      simp_all [MfAudit.Mma.linearSeparation, MfAudit.Mma.bankLinear]

-- The two coordinate equalities express a collision. In each case the domain
-- and rectangle have the same finite cardinality (512, 256, 128).
theorem aFragmentInjective (l r b l' r' b' : ℕ)
    (hl : l < 32) (hr : r < 4) (hb : b < 4)
    (hl' : l' < 32) (hr' : r' < 4) (hb' : b' < 4) :
    let m := l / 4 + 8 * (r % 2)
    let k := 4 * (l % 4) + b + 16 * (r / 2)
    m < 16 ∧ k < 32 ∧ (m = l' / 4 + 8 * (r' % 2) →
      k = 4 * (l' % 4) + b' + 16 * (r' / 2) → l = l' ∧ r = r' ∧ b = b') := by
        intro m
        intro k
        refine ⟨?_, ?_⟩
        · omega
        · refine ⟨?_, ?_⟩
          · omega
          · intro h
            intro h1
            refine ⟨?_, ?_⟩
            · omega
            · refine ⟨?_, ?_⟩
              · omega
              · omega

theorem bFragmentInjective (l r b l' r' b' : ℕ)
    (hl : l < 32) (hr : r < 2) (hb : b < 4)
    (hl' : l' < 32) (hr' : r' < 2) (hb' : b' < 4) :
    let n := l / 4
    let k := 4 * (l % 4) + b + 16 * r
    n < 8 ∧ k < 32 ∧ (n = l' / 4 →
      k = 4 * (l' % 4) + b' + 16 * r' → l = l' ∧ r = r' ∧ b = b') := by
        intro n
        intro k
        refine ⟨?_, ?_⟩
        · omega
        · refine ⟨?_, ?_⟩
          · omega
          · intro h
            intro h1
            refine ⟨?_, ?_⟩
            · omega
            · refine ⟨?_, ?_⟩
              · omega
              · omega

theorem cFragmentInjective (l r l' r' : ℕ) (hl : l < 32) (hr : r < 4)
    (hl' : l' < 32) (hr' : r' < 4) :
    let m := l / 4 + 8 * (r / 2)
    let n := 2 * (l % 4) + r % 2
    m < 16 ∧ n < 8 ∧ (m = l' / 4 + 8 * (r' / 2) →
      n = 2 * (l' % 4) + r' % 2 → l = l' ∧ r = r') := by
        intro m
        intro n
        refine ⟨?_, ?_⟩
        · omega
        · refine ⟨?_, ?_⟩
          · omega
          · intro h
            intro h1
            refine ⟨?_, ?_⟩
            · omega
            · omega

end MfAudit.Mma
