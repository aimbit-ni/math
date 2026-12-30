-- SPDX-License-Identifier: MIT
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-! Address arithmetic for the 32-bank model in `tilecert_shq8_test.cpp`.
All shared-memory addresses here are in 32-bit words. A phase index selects
the low or high eight columns of one row. The next two phases repeat on
the next row. No instruction scheduling or latency assumptions are used. -/
namespace TundraAudit.TileCert

/-- Nullable, NUL-terminated input represented by the bytes before its terminator. -/
def parseMode : Option (List UInt8) → Bool
  | some [b] => b == 49
  | _ => false

theorem parseMode_strict (v : Option (List UInt8)) :
    parseMode v = true ↔ v = some [49] := by
  constructor
  · intro h
    rcases v with _ | ⟨_ | ⟨_, _ | _⟩⟩ <;> simp_all [parseMode]
  · intro h
    subst h
    rfl

/-- The first coordinate of the phase is the row's low two bits.
The row base is a multiple of 128 words, so it cancels modulo 32. -/
def skSwz (r c : ℕ) := (c ^^^ (r &&& 3)) * 4

/-- Reducing the row to its residue preserves every bank in the actual 32 × 64 array. -/
theorem row_reduction :
    ∀ (r : Fin 32) (c : Fin 16),
      2 * (64 * r.val + skSwz r.val c.val) % 32 =
        2 * skSwz (Fin.ofNat 4 r.val).val c.val % 32 := by
  intro r c
  decide +revert +kernel

def halfOffset (c k : ℕ) := (k ^^^ ((c >>> 2) &&& 1)) * 2

def flipFirst (c : ℕ) := ((c >>> 2) &&& 1) != 0

/-- Flatten lane and word to `x = 4*lane + word`. Offset units are uint2. -/
def skBank (r : Fin 4) (p k : Fin 2) (x : Fin 32) : Fin 32 :=
  let c := 8 * p.val + x.val / 4
  Fin.ofNat 32 (2 * (skSwz r.val c + halfOffset c k.val) + x.val % 4)

def skSource (r : Fin 4) (k : Fin 2) (b : Fin 32) : Fin 32 :=
  Fin.ofNat 32 (16 * ((b.val / 4 % 2) ^^^ k.val) + 4 * (b.val / 8 ^^^ r.val) + b.val % 4)

/-- TC-1. An explicit two-sided inverse certifies distinctness and complete coverage. -/
theorem sk_bank_permutation :
    ∀ (r : Fin 4) (p k : Fin 2) (x : Fin 32),
      skSource r k (skBank r p k x) = x ∧ skBank r p k (skSource r k x) = x := by
  intro r p k x
  refine ⟨?_, ?_⟩
  · decide +revert +kernel
  · decide +revert +kernel

def stockWord (r : Fin 4) (p k : Fin 2) (x : Fin 32) : ℕ :=
  2 * (skSwz r.val (8 * p.val + x.val / 4) + 2 * k.val) + x.val % 4

/-- Stock lanes c and c+4 issue different addresses exactly 32 words apart. -/
theorem stock_two_way :
    ∀ (r : Fin 4) (p k : Fin 2) (x : Fin 16),
      stockWord r p k (Fin.ofNat 32 (x.val + 16)) =
        stockWord r p k (Fin.ofNat 32 x.val) + 32 := by
  intro r p k x
  decide +revert +kernel

/-- Recovering the source modulo 16 bounds the multiplicity by two. -/
theorem stock_recovers_pair :
    ∀ (r : Fin 4) (p k : Fin 2) (x : Fin 32),
      let b := stockWord r p k x % 32
      4 * (b / 8 ^^^ r.val) + b % 4 = x.val % 16 := by
  intro r p k x b
  decide +revert +kernel

/-- A write is its uint2 offset and its complete 128-bit payload. -/
def stores (c : Fin 16) (lo hi : BitVec 128) :=
  if flipFirst c.val then
    ((halfOffset c.val 0, hi), (halfOffset c.val 1, lo))
  else
    ((halfOffset c.val 0, lo), (halfOffset c.val 1, hi))

theorem halves_order :
    ∀ c : Fin 16, (flipFirst c.val = true ∧ halfOffset c.val 0 = 2 ∧ halfOffset c.val 1 = 0) ∨
      (flipFirst c.val = false ∧ halfOffset c.val 0 = 0 ∧ halfOffset c.val 1 = 2) := by
  intro c
  grind [TundraAudit.TileCert.flipFirst, TundraAudit.TileCert.halfOffset]

theorem unchanged_writes (c : Fin 16) (lo hi : BitVec 128) :
    stores c lo hi = ((0, lo), (2, hi)) ∨ stores c lo hi = ((2, hi), (0, lo)) := by
  grind [stores, halves_order]

/-- Stride 33. Head, row offset, block and component add a common translation. -/
def redStock (base : ℕ) (lane : Fin 32) :=
  (base + 33 * (lane.val / 4) + 2 * (lane.val % 4)) % 32

/-- Four distinct lanes hit bank (base + 6) mod 32. -/
theorem red_four_way (base : ℕ) :
    redStock base 3 = redStock base 10 ∧ redStock base 10 = redStock base 17 ∧
    redStock base 17 = redStock base 24 := by
  refine ⟨?_, ?_⟩
  · simp [redStock]; omega
  · refine ⟨?_, ?_⟩
    · simp [redStock]; omega
    · simp [redStock]; omega

/-- Within each fixed thread-in-group class, the bank determines the lane.
There are exactly four such classes. -/
theorem red_multiplicity (base : ℕ) (x y : Fin 32)
    (h : redStock base x = redStock base y) (ht : x.val % 4 = y.val % 4) :
    x = y := by
  simp_all [redStock]; omega

/-- TC-2. Flatten a half-warp as `x = 2*lane + component`.
The four-row phase translation is 160 words, a multiple of 32. -/
def redBank (n : Fin 4) (p : Fin 2) (x : Fin 32) : Fin 32 :=
  Fin.ofNat 32 ((4 * p.val + x.val / 8) * 40 + n.val * 8 + 2 * (x.val / 2 % 4) + x.val % 2)

def redSource (n : Fin 4) (b : Fin 32) : Fin 32 :=
  Fin.ofNat 32 (b.val + 32 - n.val * 8)

theorem red_bank_permutation :
    ∀ (n : Fin 4) (p : Fin 2) (x : Fin 32),
      redSource n (redBank n p x) = x ∧ redBank n p (redSource n x) = x := by
  intro n p x
  refine ⟨?_, ?_⟩
  · grind [TundraAudit.TileCert.redSource, TundraAudit.TileCert.redBank]
  · grind [TundraAudit.TileCert.redBank, TundraAudit.TileCert.redSource]

theorem red_layout :
    (∀ row blockIdx tig : ℕ, ((row * 40 + blockIdx * 8 + 2 * tig) * 4) % 8 = 0) ∧
    4 * 16 * 40 * 4 = 10240 ∧ 10240 ≤ 32 * 64 * 8 := by
  refine ⟨?_, ?_⟩
  · intro row blockIdx tig
    omega
  · decide

/-- TC-3. Clear the low two bits of the incremented 64-bit stride. -/
def align (b : BitVec 64) : BitVec 64 := (b + 3) >>> 2 <<< 2

theorem align_mask (b : BitVec 64) : align b = (b + 3) &&& ~~~3 := by
  simp [align, BitVec.shiftLeft_ushiftRight]

theorem align_overhead (b : BitVec 64) (h : b.toNat + 3 < 2 ^ 63) :
    b.toNat ≤ (align b).toNat ∧ (align b).toNat ≤ b.toNat + 3 ∧
    ((align b).toNat - b.toNat) * 256 * 4 ≤ 3072 := by
  refine ⟨?_, ?_⟩
  · simp [align]; omega
  · refine ⟨?_, ?_⟩
    · simp [align]; omega
    · simp [align]; omega

theorem align_two_kib (b : BitVec 64) (h : b.toNat + 3 < 2 ^ 63) (hb : b.toNat % 4 = 2) :
    ((align b).toNat - b.toNat) * 256 * 4 = 2048 := by
  simp [TundraAudit.TileCert.align]
  omega

/-- Only the two low bits of each factor enter the byte offset modulo 16. -/
def lead (q b : BitVec 64) : ℕ :=
  ((16 - (((q.toNat % 4) * (b.toNat % 4) * 4) % 16)) / 4) % 4

/-- Reducing the factors before multiplying does not alter the 16-byte offset. -/
theorem byte_residue (x y : ℕ) :
    x * y * 4 % 16 = ((x % 4) * (y % 4) * 4) % 16 := by
  have := Nat.mul_mod x y 4
  omega

/-- Recover the source byte-mask formula before reducing either factor. -/
theorem lead_byte_formula (q b : BitVec 64) :
    lead q b = (((16 - ((q.toNat * b.toNat * 4) &&& (2^4 - 1))) >>> 2) &&& (2^2 - 1)) := by
  have := byte_residue q.toNat b.toNat
  simp only [lead, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]; omega

theorem every_row_aligned (q b : BitVec 64) : lead q (align b) = 0 := by
  simp [lead, align, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

theorem stock_peel (q b : BitVec 64) (hb : b.toNat % 4 = 2) :
    lead q b = if q.toNat % 2 = 1 then 2 else 0 := by
  grind [TundraAudit.TileCert.lead]

end TundraAudit.TileCert

namespace TundraAudit.TileWords

/-! FP32 exponent 255, excluding the two zero significands. The host function
returns early on this entire exponent class, before rounding finite values. -/

def nan32 (u : BitVec 32) : Prop :=
  (0x7f800000 < u.toNat ∧ u.toNat < 0x80000000) ∨ 0xff800000 < u.toNat

def hostSpecial (u : BitVec 32) := u &&& 0xffffe000

def quietSpecial (u : BitVec 32) := hostSpecial u ||| 0x00400000

theorem clear_low_thirteen (u : BitVec 32) :
    u >>> 13 <<< 13 = u &&& 0xffffe000 := by simp [BitVec.shiftLeft_ushiftRight]

theorem host_truncation (u : BitVec 32) :
    (hostSpecial u).toNat = u.toNat / 8192 * 8192 := by
  rw [hostSpecial, ← clear_low_thirteen]; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

theorem host_nan_collapse (u : BitVec 32) :
    (nan32 u ∧ ((hostSpecial u).toNat = 0x7f800000 ∨ (hostSpecial u).toNat = 0xff800000)) ↔
      (0x7f800001 ≤ u.toNat ∧ u.toNat ≤ 0x7f801fff) ∨
      (0xff800001 ≤ u.toNat ∧ u.toNat ≤ 0xff801fff) := by
        constructor
        · intro h
          obtain ⟨ha, hb⟩ := h
          grind [TundraAudit.TileWords.nan32, TundraAudit.TileWords.hostSpecial,
            TundraAudit.TileWords.host_truncation, TundraAudit.TileWords.clear_low_thirteen]
        · intro h
          refine ⟨?_, ?_⟩
          · simp only [nan32]; omega
          · rw [hostSpecial, ← clear_low_thirteen]; simp only [BitVec.toNat_shiftLeft,
            BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

theorem collapsed_count :
    ((Finset.Icc 0x7f800001 0x7f801fff ∪ Finset.Icc 0xff800001 0xff801fff : Finset ℕ)).card =
      16382 := by rw [Finset.card_union_of_disjoint] <;> simp [Finset.disjoint_left]; omega

/-- Setting the quiet bit preserves sign and all eight exponent bits. -/
theorem quiet_class (u : BitVec 32) :
    (quietSpecial u).getLsbD 22 = true ∧
    ∀ i : ℕ, 23 ≤ i → (quietSpecial u).getLsbD i = u.getLsbD i := by
      refine ⟨?_, ?_⟩
      · simp only [quietSpecial, hostSpecial, BitVec.getLsbD_and, BitVec.getLsbD_or]; grind
      · intro i h
        by_cases h : 32 ≤ i <;> first | simp only [BitVec.getLsbD_of_ge _ _ h] | interval_cases i <;> simp
          [quietSpecial, hostSpecial]

/-! One turn is 2^64 ticks. Fold by reflection about a quarter turn.
The cosine sign is negative in the two central quadrants. -/

def phase (step pos : BitVec 64) := step * pos

theorem phase_add (step i j : BitVec 64) :
    phase step (i + j) = phase step i + phase step j := by grind [TundraAudit.TileWords.phase]

theorem phase_ticks (step pos : BitVec 64) :
    (phase step pos).toNat = step.toNat * pos.toNat % 2^64 := by rfl

def foldTicks (p : BitVec 64) : ℤ :=
  if p.toNat ≤ 2^62 then p.toNat
  else if p.toNat ≤ 3 * 2^62 then (2:ℤ)^63 - p.toNat
  else (p.toNat : ℤ) - 2^64

theorem fold_range (p : BitVec 64) :
    -(2:ℤ)^62 ≤ foldTicks p ∧ foldTicks p ≤ (2:ℤ)^62 := by
      refine ⟨?_, ?_⟩
      · simp [foldTicks]; omega
      · simp [foldTicks]; omega

theorem half_symmetries (p h : BitVec 64) (hh : h.toNat = 2^63) :
    foldTicks (h - p) = foldTicks p ∧ foldTicks (p + h) = -foldTicks p := by
      refine ⟨?_, ?_⟩
      · norm_num [foldTicks, BitVec.toNat_sub, BitVec.toNat_add, *]; omega
      · norm_num [foldTicks, BitVec.toNat_sub, BitVec.toNat_add, *]; omega

theorem fold_reflection (p : BitVec 64) :
    foldTicks (0x8000000000000000 - p) = foldTicks p := by apply (half_symmetries _ _ (by rfl)).1

theorem fold_odd (p : BitVec 64) : foldTicks (-p) = -foldTicks p := by simp [foldTicks]; omega

theorem fold_half_turn (p : BitVec 64) :
    foldTicks (p + 0x8000000000000000) = -foldTicks p := by apply (half_symmetries _ _ (by rfl)).2

end TundraAudit.TileWords
