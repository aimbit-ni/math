-- SPDX-License-Identifier: MIT
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TundraAudit.QuantCache

/-! Integer model of the non-NaN branch in embed_q4k.cuh.
The host special case quiets NaNs separately. -/
abbrev rne_bf16_round (u : ℕ) := (u + (32767 + ((u / 65536) % 2))) / 65536

theorem rne_below (u : ℕ) (h : u % 65536 < 32768) :
    rne_bf16_round u = u / 65536 := by grind (splits := 4) (ematch := 3)

theorem rne_above (u : ℕ) (h : u % 65536 > 32768) :
    rne_bf16_round u = u / 65536 + 1 := by grind (splits := 4) (ematch := 3)

theorem rne_tie_even (u : ℕ) (h : u % 65536 = 32768) (he : u / 65536 % 2 = 0) :
    rne_bf16_round u = u / 65536 := by grind (splits := 4) (ematch := 3)

theorem rne_tie_odd (u : ℕ) (h : u % 65536 = 32768) (ho : u / 65536 % 2 = 1) :
    rne_bf16_round u = u / 65536 + 1 := by grind (splits := 4) (ematch := 3)

theorem rne_tie_result_even (u : ℕ) (h : u % 65536 = 32768) :
    rne_bf16_round u % 2 = 0 := by grind (splits := 4) (ematch := 3)

theorem rne_half_ulp (u : ℕ) : |65536 * (rne_bf16_round u : ℤ) - u| ≤ 32768 := by grind

theorem embedding_layout : 6656 = 26 * 256 ∧ 26 * 144 = 3744 ∧ 6656 * 2 = 13312 ∧
    3744 * 32 = 13312 * 9 ∧ 12 * 8 = 16 * 6 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · rfl
          · refine ⟨?_, ?_⟩
            · rfl
            · rfl

theorem embedding_savings : 202048 * (13312 - 3744) = 1933195264 ∧
    1843 * 1048576 < 1933195264 ∧ 1933195264 * 2560 = 4719715 * 1048576 := by exact ⟨by norm_num, by exact ⟨by norm_num, by norm_num⟩⟩

/-! Q4_K scales. The three four-byte banks carry two groups of four
(scale, minimum) pairs. The index maps are total via modular reduction. -/
def idx8 (i : ℕ) : Fin 8 := ⟨i % 8, Nat.mod_lt i (Nat.succ_pos 7)⟩
def idx12 (i : ℕ) : Fin 12 := ⟨i % 12, Nat.mod_lt i (Nat.succ_pos 11)⟩

abbrev decode_q4k_scale_min (b : Fin 12 → ℕ) (s : Fin 8) : ℕ × ℕ :=
  if s.val < 4 then
    (b (idx12 s.val) % 64, b (idx12 (s.val + 4)) % 64)
  else
    (b (idx12 (s.val + 4)) % 16 + 16 * (b (idx12 (s.val - 4)) / 64),
     b (idx12 (s.val + 4)) / 16 + 16 * (b (idx12 s.val) / 64))

abbrev encode_q4k_scale_min (sc mn : Fin 8 → ℕ) (i : Fin 12) : ℕ :=
  if i.val < 4 then sc (idx8 i.val) % 64 + 64 * (sc (idx8 (i.val+4)) / 16)
  else if i.val < 8 then mn (idx8 (i.val-4)) % 64 + 64 * (mn (idx8 i.val) / 16)
  else sc (idx8 (i.val-4)) % 16 + 16 * (mn (idx8 (i.val-4)) % 16)

abbrev reencode (b : Fin 12 → ℕ) (i : Fin 12) :=
  encode_q4k_scale_min (fun s => (decode_q4k_scale_min b s).1)
    (fun s => (decode_q4k_scale_min b s).2) i

theorem decode_q4k_bounds (b : Fin 12 → ℕ) (hb : ∀ i, b i < 256) (s : Fin 8) :
    (decode_q4k_scale_min b s).1 < 64 ∧ (decode_q4k_scale_min b s).2 < 64 := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

theorem encode_q4k_byte_lt_256 (sc mn : Fin 8 → ℕ) (hs : ∀ i, sc i < 64)
    (hm : ∀ i, mn i < 64) (i : Fin 12) : encode_q4k_scale_min sc mn i < 256 := by grind (splits := 4) (ematch := 3)

section Banks
lemma idx8_val (i : ℕ) : (idx8 i).val = i % 8 := by rfl
lemma idx12_val (i : ℕ) : (idx12 i).val = i % 12 := by rfl
lemma idx8_self (s : Fin 8) : idx8 s.val = s := by grind [TundraAudit.QuantCache.idx8]
lemma idx12_self (i : Fin 12) : idx12 i.val = i := by grind [TundraAudit.QuantCache.idx12]

attribute [local grind =] idx8_val idx12_val idx8_self idx12_self
attribute [local simp] idx8_val idx12_val idx8_self idx12_self

lemma unpack_lo (x y : ℕ) (h : x < 64) : (x % 64 + 64 * (y / 16)) % 64 = x := by omega
lemma unpack_hi (x y z : ℕ) :
    (x % 16 + 16 * (y % 16)) % 16 + 16 * ((z % 64 + 64 * (x / 16)) / 64) = x := by omega
lemma unpack_min (x y z : ℕ) :
    (x % 16 + 16 * (y % 16)) / 16 + 16 * ((z % 64 + 64 * (y / 16)) / 64) = y := by omega
lemma repack_lo (x y : ℕ) :
    (x % 64) % 64 + 64 * ((y % 16 + 16 * (x / 64)) / 16) = x := by omega
lemma repack_min (x y : ℕ) (hy : y < 256) :
    (x % 64) % 64 + 64 * ((y / 16 + 16 * (x / 64)) / 16) = x := by omega
lemma repack_hi (x y z : ℕ) (hx : x < 256) :
    (x % 16 + 16 * (y / 64)) % 16 + 16 * ((x / 16 + 16 * (z / 64)) % 16) = x := by omega

attribute [local simp] unpack_lo unpack_hi unpack_min repack_lo repack_min repack_hi

-- Index arithmetic is separated from the numeric packing rules.

lemma bank_low (sc mn : Fin 8 → ℕ) (s : Fin 8) (h : s.val < 4) :
    decode_q4k_scale_min (encode_q4k_scale_min sc mn) s =
    ((sc s % 64 + 64 * (sc (idx8 (s.val + 4)) / 16)) % 64,
     (mn s % 64 + 64 * (mn (idx8 (s.val + 4)) / 16)) % 64) := by
       rw [TundraAudit.QuantCache.idx8]
       rw [← TundraAudit.QuantCache.idx8]
       grind [TundraAudit.QuantCache.idx8]

lemma bank_high (sc mn : Fin 8 → ℕ) (s : Fin 8) (h : 4 ≤ s.val) :
    decode_q4k_scale_min (encode_q4k_scale_min sc mn) s =
    ((sc s % 16 + 16 * (mn s % 16)) % 16 + 16 * ((sc (idx8 (s.val-4)) % 64 + 64 * (sc s / 16)) / 64),
     (sc s % 16 + 16 * (mn s % 16)) / 16 + 16 * ((mn (idx8 (s.val-4)) % 64 + 64 * (mn s / 16)) / 64)) := by
       rw [TundraAudit.QuantCache.idx8]
       rw [← TundraAudit.QuantCache.idx8]
       grind [TundraAudit.QuantCache.idx8]

lemma low_byte (b : Fin 12 → ℕ) (i : Fin 12) (h : i.val < 4) :
    reencode b i = (b i % 64) % 64 + 64 * ((b (idx12 (i.val+8)) % 16 + 16 * (b i / 64)) / 16) := by grind [TundraAudit.QuantCache.idx12]

lemma middle_byte (b : Fin 12 → ℕ) (i : Fin 12) (h : 4 ≤ i.val) (u : i.val < 8) :
    reencode b i = (b i % 64) % 64 + 64 * ((b (idx12 (i.val+4)) / 16 + 16 * (b i / 64)) / 16) := by grind [TundraAudit.QuantCache.idx12]

lemma high_byte (b : Fin 12 → ℕ) (i : Fin 12) (h : 8 ≤ i.val) :
    reencode b i = (b i % 16 + 16 * (b (idx12 (i.val-8)) / 64)) % 16 +
      16 * ((b i / 16 + 16 * (b (idx12 (i.val-4)) / 64)) % 16) := by grind [TundraAudit.QuantCache.idx12]

-- Keep the selector opaque while reasoning from the bank equations.
end Banks
def unpackPacked (sc mn : Fin 8 → ℕ) (s : Fin 8) :=
  decode_q4k_scale_min (encode_q4k_scale_min sc mn) s
def packUnpacked (b : Fin 12 → ℕ) (i : Fin 12) := reencode b i

grind_pattern bank_low => unpackPacked sc mn s
grind_pattern bank_high => unpackPacked sc mn s
grind_pattern low_byte => packUnpacked b i
grind_pattern middle_byte => packUnpacked b i
grind_pattern high_byte => packUnpacked b i
attribute [local grind =] unpackPacked packUnpacked

theorem decode_encode_q4k_id (sc mn : Fin 8 → ℕ) (hs : ∀ i, sc i < 64)
    (hm : ∀ i, mn i < 64) (s : Fin 8) :
    unpackPacked sc mn s = (sc s, mn s) := by
      have hc0 := hs s
      have hc1 := hm s
      grind

theorem encode_decode_q4k_id (b : Fin 12 → ℕ) (hb : ∀ i, b i < 256) (i : Fin 12) :
    packUnpacked b i = b i := by
      have hc0 := hb i
      first | linarith | nlinarith | grind

/-! Each lane writes thirteen positions. Explicit inverses certify coverage
and uniqueness without enumerating 6656 threads. -/
abbrev ctaIndex (j : Fin 13) (t : Fin 512) := 512 * j.val + t.val
abbrev blockIndex (j : Fin 13) (t : Fin 512) := 2 * j.val + t.val / 32 / 8
abbrev subIndex (t : Fin 512) := t.val / 32 % 8
abbrev laneIndex (t : Fin 512) := t.val % 32
abbrev threadIndex (b s l : ℕ) := 256 * (b % 2) + 32 * s + l

theorem cta_bounds (j : Fin 13) (t : Fin 512) :
    ctaIndex j t < 6656 ∧ blockIndex j t < 26 ∧ subIndex t < 8 ∧ laneIndex t < 32 := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)

      · refine ⟨?_, ?_⟩
        · grind (splits := 4) (ematch := 3)

        · refine ⟨?_, ?_⟩
          · grind (splits := 4) (ematch := 3)
          · grind (splits := 4) (ematch := 3)

theorem cta_inverse (x : Fin 6656) :
    x.val / 512 < 13 ∧ x.val % 512 < 512 ∧ 512 * (x.val / 512) + x.val % 512 = x.val := by
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · omega
        · omega

theorem cta_recover_indices (j : Fin 13) (t : Fin 512) :
    ctaIndex j t / 512 = j.val ∧ ctaIndex j t % 512 = t.val := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · norm_num

theorem warp_recover_indices (j : Fin 13) (t : Fin 512) :
    blockIndex j t / 2 = j.val ∧ threadIndex (blockIndex j t) (subIndex t) (laneIndex t) = t.val := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

theorem warp_inverse (b : Fin 26) (s : Fin 8) (l : Fin 32) :
    let t := threadIndex b.val s.val l.val
    b.val / 2 < 13 ∧ t < 512 ∧ 2 * (b.val / 2) + t / 32 / 8 = b.val ∧
      t / 32 % 8 = s.val ∧ t % 32 = l.val := by
        intro t
        refine ⟨?_, ?_⟩
        · omega
        · refine ⟨?_, ?_⟩
          · (dsimp +zetaDelta only at *; first | rfl | assumption | omega | grind)
          · refine ⟨?_, ?_⟩
            · (dsimp +zetaDelta only at *; first | rfl | assumption | omega | grind)
            · refine ⟨?_, ?_⟩
              · grind (splits := 4) (ematch := 3)
              · grind (splits := 4) (ematch := 3)

abbrev WorkItem := Fin 13 × Fin 512
abbrev WarpAddress := Fin 26 × Fin 8 × Fin 32

abbrev writeIndex (w : WorkItem) : Fin 6656 :=
  ⟨ctaIndex w.1 w.2, (cta_bounds w.1 w.2).1⟩
abbrev writeOwner (x : Fin 6656) : WorkItem :=
  (⟨x.val / 512, (cta_inverse x).1⟩, ⟨x.val % 512, (cta_inverse x).2.1⟩)

abbrev warpAddress (w : WorkItem) : WarpAddress :=
  (⟨blockIndex w.1 w.2, (cta_bounds w.1 w.2).2.1⟩,
   ⟨subIndex w.2, (cta_bounds w.1 w.2).2.2.1⟩, ⟨laneIndex w.2, (cta_bounds w.1 w.2).2.2.2⟩)
abbrev warpOwner (a : WarpAddress) : WorkItem :=
  (⟨a.1.val / 2, (warp_inverse a.1 a.2.1 a.2.2).1⟩,
   ⟨threadIndex a.1.val a.2.1.val a.2.2.val, (warp_inverse a.1 a.2.1 a.2.2).2.1⟩)

theorem write_left_inv (w : WorkItem) : writeOwner (writeIndex w) = w := by grind (splits := 4) (ematch := 3)

theorem write_right_inv (x : Fin 6656) : writeIndex (writeOwner x) = x := by grind (splits := 4) (ematch := 3)

theorem warp_left_inv (w : WorkItem) : warpOwner (warpAddress w) = w := by grind (splits := 4) (ematch := 3)

theorem warp_right_inv (a : WarpAddress) : warpAddress (warpOwner a) = a := by grind (splits := 4) (ematch := 3)

def ctaBijection : WorkItem ≃ Fin 6656 :=
  ⟨writeIndex, writeOwner, write_left_inv, write_right_inv⟩

def warpBijection : WorkItem ≃ WarpAddress :=
  ⟨warpAddress, warpOwner, warp_left_inv, warp_right_inv⟩

/-! project_kernel, exact arithmetic on one group. -/
lemma affine_term (c a s m x : ℤ) : (s * c - m) * (x * a) = (s * (c * a) - m * a) * x := by linarith

theorem affine_dp4a (c a : ℕ → ℤ) (scale minimum act_scale : ℤ) :
    (scale * (∑ i ∈ Finset.range 16, c i * a i) - minimum * (∑ i ∈ Finset.range 16, a i)) * act_scale =
    ∑ i ∈ Finset.range 16, (scale * c i - minimum) * (act_scale * a i) := by
      rw [show ∑ i ∈ Finset.range 16, (scale * c i - minimum) * (act_scale * a i) = scale * act_scale * ∑ i ∈ Finset.range 16, c i * a i + -(minimum * act_scale) * ∑ i ∈ Finset.range 16, a i from (Finset.sum_congr rfl fun i _ => show (scale * c i - minimum) * (act_scale * a i) = scale * act_scale * (c i * a i) + -(minimum * act_scale) * a i from by ring).trans (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm))]
      ring

lemma sumEnvelope (f : ℕ → ℤ) (b : ℤ) (h : ∀ i ∈ Finset.range 16, |f i| ≤ b) :
    (∑ i ∈ Finset.range 16, |f i|) ≤ (Finset.range 16).card • b := by apply Finset.sum_le_card_nsmul; assumption

lemma triangle (f : ℕ → ℤ) :
    |∑ i ∈ Finset.range 16, f i| ≤ ∑ i ∈ Finset.range 16, |f i| := by apply Finset.abs_sum_le_sum_abs

lemma card16 (b : ℤ) : (Finset.range 16).card • b = 16 * b := by rfl

theorem dotEnvelope (f : ℕ → ℤ) (b : ℤ) (h : ∀ i ∈ Finset.range 16, |f i| ≤ b) :
    |∑ i ∈ Finset.range 16, f i| ≤ 16 * b := by linarith [TundraAudit.QuantCache.triangle f, TundraAudit.QuantCache.sumEnvelope f b h, TundraAudit.QuantCache.card16 b]

lemma product_bound (c a : ℤ) (hc : |c| ≤ 128) (ha : |a| ≤ 127) :
    |c * a| ≤ 128 * 127 := by exact le_trans (le_of_eq_of_le (Eq.trans (Eq.trans (abs_mul c a) (Eq.symm (abs_mul c a))) (abs_mul c a)) (mul_le_mul_of_nonneg_left ha (by positivity))) (mul_le_mul_of_nonneg_right hc (by positivity))

lemma products (c a : ℕ → ℤ) (hc : ∀ i ∈ Finset.range 16, |c i| ≤ 128)
    (ha : ∀ i ∈ Finset.range 16, |a i| ≤ 127) :
    ∀ i ∈ Finset.range 16, |c i * a i| ≤ 128 * 127 := by
      intro i h
      exact TundraAudit.QuantCache.product_bound (c i) (a i) (hc i h) (ha i h)

lemma product_sum (c a : ℕ → ℤ) (hp : ∀ i ∈ Finset.range 16, |c i * a i| ≤ 128 * 127) :
    |∑ i ∈ Finset.range 16, c i * a i| ≤ 260096 := by linarith [TundraAudit.QuantCache.dotEnvelope (fun i => c i * a i) (128 * 127) hp]

attribute [local aesop safe apply] product_sum
attribute [local aesop safe forward] products

lemma dp4a_dot (c a : ℕ → ℤ) (hc : ∀ i ∈ Finset.range 16, |c i| ≤ 128)
    (ha : ∀ i ∈ Finset.range 16, |a i| ≤ 127) :
    |∑ i ∈ Finset.range 16, c i * a i| ≤ 260096 := by
      apply TundraAudit.QuantCache.product_sum
      intro i h
      apply TundraAudit.QuantCache.products <;> assumption

lemma dp4a_sum (a : ℕ → ℤ) (ha : ∀ i ∈ Finset.range 16, |a i| ≤ 127) :
    |∑ i ∈ Finset.range 16, a i| ≤ 2032 := by linarith [TundraAudit.QuantCache.dotEnvelope a 127 ha]

-- Both absolute accumulator envelopes fit with more than 2000-fold headroom.
theorem dp4a_int32_safe :
    (260096 : ℤ) * 2000 < 2^31 - 1 ∧ (2032 : ℤ) * 2000 < 2^31 - 1 := by
      refine ⟨?_, ?_⟩
      · omega
      · omega

-- Routes are indexed by occurrence so repeated experts retain their multiplicities.

theorem tiered_execute_partition_exact (routes : Finset ℕ) (slot : ℕ → ℤ) (output : ℕ → ℤ) :
    (∑ i ∈ routes with slot i = -1, output i) + (∑ i ∈ routes with slot i ≠ -1, output i) =
    ∑ i ∈ routes, output i := by apply Finset.sum_filter_add_sum_filter_not

/-! VramHotCache::victim. A trace is indexed by elapsed probes. The
first lap visits each position once. On reaching lap two, every slotEligible
referenced entry has had its second chance. A protected entry is skipped
before the reference test. The sentinel tick represents loop exhaustion. -/
section ClockScan
structure Slot where
  key : ℤ
  referenced : Bool
  slot_batch : ℕ

structure VramHotCache where
  pinned : ℕ
  ring : ℕ
  hand : ℕ
  batch : ℕ
  slots : ℕ → Slot
  valid_hand : hand < ring ∨ hand = 0

abbrev MISS : ℤ := -1

-- The two branches implement a single wrap, including on the second lap.
abbrev rotate (n h d : ℕ) := if h + d < n then h + d else h + d - n
abbrev distance (n h j : ℕ) := if h ≤ j then j - h else n + j - h
abbrev lapIndex (n t : ℕ) := if t < n then t else t - n
def probe (c : VramHotCache) (t : ℕ) :=
  c.pinned + rotate c.ring c.hand (lapIndex c.ring t)

theorem rotation_inverse (n h j : ℕ) (hh : h < n ∨ h = 0) (hj : j < n) :
    distance n h j < n ∧ rotate n h (distance n h j) = j := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

theorem rotation_distance (n h d : ℕ) (hh : h < n ∨ h = 0) (hd : d < n) :
    distance n h (rotate n h d) = d ∧ rotate n h d < n := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

attribute [local simp, local grind =] probe

theorem probe_bounds (c : VramHotCache) (t : ℕ) (ht : t < 2 * c.ring) :
    c.pinned ≤ probe c t ∧ probe c t < c.pinned + c.ring := by
      refine ⟨?_, ?_⟩
      · simp
      · have := @TundraAudit.QuantCache.VramHotCache.valid_hand
        (have hc0 := this c; first | linarith | nlinarith | grind)

theorem probe_laps (c : VramHotCache) (d : ℕ) (hd : d < c.ring) :
    probe c (c.ring + d) = probe c d := by grind (splits := 4) (ematch := 3)

abbrev slotEligible (c : VramHotCache) (t : ℕ) :=
  (c.slots (probe c t)).slot_batch ≠ c.batch ∧
  (t ≥ c.ring ∨ (c.slots (probe c t)).referenced = false)

abbrev stopping (c : VramHotCache) (t : ℕ) :=
  t = 2 * c.ring ∨ (t < 2 * c.ring ∧ slotEligible c t)

lemma stop_exists (c : VramHotCache) : ∃ t, stopping c t := by norm_num at *

open scoped Classical
noncomputable def stopTick (c : VramHotCache) := Nat.find (stop_exists c)

lemma stop_spec (c : VramHotCache) : stopping c (stopTick c) := by apply Nat.find_spec

lemma first_stop (c : VramHotCache) (t : ℕ) (ht : stopping c t) : stopTick c ≤ t := by apply Nat.find_min'; assumption

noncomputable def victim (c : VramHotCache) : ℤ :=
  if stopTick c < 2 * c.ring then (probe c (stopTick c) : ℤ) else MISS

noncomputable abbrev iterations (c : VramHotCache) := min (stopTick c + 1) (2 * c.ring)

attribute [local simp] victim
theorem victim_ring_zero (c : VramHotCache) (h : c.ring = 0) :
    iterations c = 0 ∧ victim c = MISS := by
      refine ⟨?_, ?_⟩
      · norm_num [*]
      · norm_num [*]

attribute [local grind =] victim
grind_pattern probe_bounds => probe c t
grind_pattern stop_spec => stopTick c

lemma hand_valid (c : VramHotCache) : c.hand < c.ring ∨ c.hand = 0 := by apply TundraAudit.QuantCache.VramHotCache.valid_hand
grind_pattern hand_valid => c.hand

theorem victim_never_evicts_pinned (c : VramHotCache) (h : victim c ≠ MISS) :
    (c.pinned : ℤ) ≤ victim c ∧ victim c < (c.pinned : ℤ) + c.ring := by
      refine ⟨?_, ?_⟩
      · have := @TundraAudit.QuantCache.probe_bounds
        (cases c; simp only [TundraAudit.QuantCache.victim, TundraAudit.QuantCache.probe, TundraAudit.QuantCache.stopTick] at *; first | rfl | grind)
      · (cases c; simp only [TundraAudit.QuantCache.victim, TundraAudit.QuantCache.stopTick, TundraAudit.QuantCache.probe] at *; first | rfl | grind)

theorem victim_never_evicts_current_batch (c : VramHotCache) (pos : ℕ)
    (h : victim c = pos) : (c.slots pos).slot_batch ≠ c.batch := by
      intro h1
      have c_1 := c.valid_hand
      have := @TundraAudit.QuantCache.stop_spec
      cases c
      simp only [TundraAudit.QuantCache.victim, TundraAudit.QuantCache.stopTick, TundraAudit.QuantCache.probe] at *
      first | rfl | grind

abbrev stamp (c : VramHotCache) (ids : List ℤ) : VramHotCache :=
  { c with slots := fun p => if (c.slots p).key ∈ ids then
      { c.slots p with slot_batch := c.batch, referenced := true } else c.slots p }

theorem stamp_hits (c : VramHotCache) (ids : List ℤ) (p : ℕ) (h : (c.slots p).key ∈ ids) :
    ((stamp c ids).slots p).slot_batch = c.batch ∧ ((stamp c ids).slots p).referenced = true := by
      refine ⟨?_, ?_⟩
      · norm_num [*]
      · norm_num [*]

grind_pattern victim_never_evicts_current_batch => victim c, c.slots pos
grind_pattern victim_never_evicts_pinned => victim c

lemma protected_position (c : VramHotCache) (p : ℕ) (h : (c.slots p).slot_batch = c.batch) :
    victim c ≠ p := by
      intro h1
      apply TundraAudit.QuantCache.victim_never_evicts_current_batch <;> assumption

lemma hit_batch (c : VramHotCache) (ids : List ℤ) (p : ℕ) (h : (c.slots p).key ∈ ids) :
    ((stamp c ids).slots p).slot_batch = (stamp c ids).batch := by norm_num [*]

attribute [local aesop safe apply] protected_position hit_batch
attribute [local simp] hit_batch protected_position

theorem no_intra_batch_self_eviction (c : VramHotCache) (ids : List ℤ) (p : ℕ)
    (h : (c.slots p).key ∈ ids) : victim (stamp c ids) ≠ p := by
      intro h1
      have c_1 := c.valid_hand
      cases c
      simp only [TundraAudit.QuantCache.victim, TundraAudit.QuantCache.stopTick, TundraAudit.QuantCache.probe] at *
      grind

abbrev secondVisit (c : VramHotCache) (j : ℕ) := c.ring + distance c.ring c.hand j

lemma second_visit_arithmetic (n h j : ℕ) (hh : h < n ∨ h = 0) (hj : j < n) :
    n + distance n h j < 2*n ∧ rotate n h (lapIndex n (n + distance n h j)) = j := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

attribute [local aesop safe apply] hand_valid

lemma distance_bound (c : VramHotCache) (j : ℕ) (hj : j < c.ring) :
    secondVisit c j < 2 * c.ring := by grind (splits := 4) (ematch := 3)

lemma hand_at_distance (c : VramHotCache) (j : ℕ) (hj : j < c.ring) :
    rotate c.ring c.hand (lapIndex c.ring (secondVisit c j)) = j := by
      have c_1 := c.valid_hand
      grind (splits := 4) (ematch := 3)

theorem second_visit_position (c : VramHotCache) (j : ℕ) (hj : j < c.ring) :
    secondVisit c j < 2 * c.ring ∧ probe c (secondVisit c j) = c.pinned + j := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.QuantCache.distance_bound; assumption
      · aesop (add safe TundraAudit.QuantCache.hand_at_distance)

def retryTick (c : VramHotCache) (j : ℕ) := secondVisit c j

grind_pattern second_visit_position => retryTick c j
attribute [local grind =] retryTick

lemma retry_stops (c : VramHotCache) (j t : ℕ) (h : t < 2 * c.ring ∧ probe c t = c.pinned + j)
    (ht : c.ring ≤ t) (ha : (c.slots (c.pinned+j)).slot_batch ≠ c.batch) : stopping c t := by
      obtain ⟨ha1, hb⟩ := h
      have c_1 := c.valid_hand
      cases c
      simp only at *
      grind

end ClockScan

lemma stop_at_second_visit (c : VramHotCache) (j : ℕ)
    (ha : (c.slots (c.pinned+j)).slot_batch ≠ c.batch)
    (hs : secondVisit c j < 2 * c.ring ∧ probe c (secondVisit c j) = c.pinned + j) :
    stopping c (secondVisit c j) := by
      obtain ⟨hsa, hsb⟩ := hs
      apply TundraAudit.QuantCache.retry_stops <;> (try assumption) <;> first | omega | norm_num

attribute [local aesop safe apply] second_visit_position stop_at_second_visit

lemma available_stops (c : VramHotCache) (j : ℕ) (hj : j < c.ring)
    (ha : (c.slots (c.pinned+j)).slot_batch ≠ c.batch) : stopping c (secondVisit c j) := by aesop (add safe TundraAudit.QuantCache.stop_at_second_visit)

attribute [local aesop safe apply] first_stop available_stops

lemma available_time (c : VramHotCache) (j : ℕ) (hj : j < c.ring)
    (ha : (c.slots (c.pinned+j)).slot_batch ≠ c.batch) : stopTick c ≤ secondVisit c j := by aesop (add safe TundraAudit.QuantCache.first_stop)

grind_pattern available_time => c.slots (c.pinned + j)

lemma available_success (c : VramHotCache) (j : ℕ) (hj : j < c.ring)
    (ha : (c.slots (c.pinned+j)).slot_batch ≠ c.batch) : stopTick c < 2 * c.ring := by linarith [TundraAudit.QuantCache.available_time c j hj ha, TundraAudit.QuantCache.distance_bound c j hj]

section ClockIndex
attribute [local simp] probe victim
attribute [local grind =] probe victim retryTick
lemma locate (p n : ℕ) (v : ℤ) (hv : (p : ℤ) ≤ v ∧ v < (p : ℤ) + n) :
    v.toNat - p < n ∧ v = ((p + (v.toNat - p) : ℕ) : ℤ) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨hva, hvb⟩ := hv
        omega
      · obtain ⟨hva, hvb⟩ := hv
        omega

lemma successful_index (c : VramHotCache) (h : victim c ≠ MISS) :
    (victim c).toNat - c.pinned < c.ring ∧
    victim c = ((c.pinned + ((victim c).toNat - c.pinned) : ℕ) : ℤ) := by
      refine ⟨?_, ?_⟩
      · have h_inst := TundraAudit.QuantCache.victim_never_evicts_pinned c h
        obtain ⟨h_insta, h_instb⟩ := h_inst
        omega
      · have h_inst := TundraAudit.QuantCache.victim_never_evicts_pinned c h
        obtain ⟨h_insta, h_instb⟩ := h_inst
        omega

grind_pattern successful_index => victim c

noncomputable def localIndex (c : VramHotCache) := (victim c).toNat - c.pinned

lemma index_lt (c : VramHotCache) (h : victim c ≠ MISS) : localIndex c < c.ring := by
  have c_1 := c.valid_hand
  rw [TundraAudit.QuantCache.localIndex]
  rw [← TundraAudit.QuantCache.localIndex]
  cases c
  simp only [TundraAudit.QuantCache.localIndex, TundraAudit.QuantCache.victim, TundraAudit.QuantCache.stopTick, TundraAudit.QuantCache.probe] at *
  grind

lemma chosen_eq (c : VramHotCache) (h : victim c ≠ MISS) :
    victim c = ((c.pinned + localIndex c : ℕ) : ℤ) := by
      have c_1 := c.valid_hand
      rw [TundraAudit.QuantCache.localIndex]
      rw [← TundraAudit.QuantCache.localIndex]
      cases c
      simp only [TundraAudit.QuantCache.victim, TundraAudit.QuantCache.localIndex, TundraAudit.QuantCache.stopTick, TundraAudit.QuantCache.probe] at *
      grind

end ClockIndex

grind_pattern chosen_eq => localIndex c
attribute [local aesop safe apply] victim_never_evicts_current_batch chosen_eq

lemma chosen_unprotected (c : VramHotCache) (h : victim c ≠ MISS) :
    (c.slots (c.pinned + localIndex c)).slot_batch ≠ c.batch := by
      intro h1
      have c_1 := c.valid_hand
      have := @TundraAudit.QuantCache.victim_never_evicts_current_batch
      aesop (add safe TundraAudit.QuantCache.chosen_eq)

lemma success_available (c : VramHotCache) (h : victim c ≠ MISS) :
    localIndex c < c.ring ∧ (c.slots (c.pinned + localIndex c)).slot_batch ≠ c.batch := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.QuantCache.index_lt; assumption
      · intro h1
        apply TundraAudit.QuantCache.chosen_unprotected <;> assumption

section Limit
attribute [local simp] probe victim
attribute [local grind =] probe victim

lemma found_before_limit (c : VramHotCache) (h : stopTick c < 2*c.ring) : victim c ≠ MISS := by
  intro h1
  have c_1 := c.valid_hand
  cases c
  simp only at *
  grind

end Limit
grind_pattern available_success => c.slots (c.pinned + j)
grind_pattern found_before_limit => victim c
attribute [local aesop safe apply] found_before_limit
attribute [local aesop safe forward] available_success

lemma found_when_available (c : VramHotCache) (j : ℕ) (hj : j < c.ring)
    (ha : (c.slots (c.pinned+j)).slot_batch ≠ c.batch) : victim c ≠ MISS := by
      intro h
      have c_1 := c.valid_hand
      have := @TundraAudit.QuantCache.found_before_limit
      have := @TundraAudit.QuantCache.available_success
      have hc0 := this c
      have hc1 := this c j hj ha
      grind

grind_pattern success_available => victim c
grind_pattern index_lt => victim c
grind_pattern chosen_unprotected => victim c
lemma witness_at (c : VramHotCache) (j : ℕ)
    (hj : j < c.ring ∧ (c.slots (c.pinned+j)).slot_batch ≠ c.batch) :
    ∃ k < c.ring, (c.slots (c.pinned+k)).slot_batch ≠ c.batch := by
      obtain ⟨hja, hjb⟩ := hj
      grind (splits := 4) (ematch := 3)

grind_pattern witness_at => c.slots (c.pinned + j)
attribute [local aesop safe forward] success_available witness_at

lemma available_witness (c : VramHotCache) (h : victim c ≠ MISS) :
    ∃ j < c.ring, (c.slots (c.pinned+j)).slot_batch ≠ c.batch := by
      have c_1 := c.valid_hand
      aesop (add safe TundraAudit.QuantCache.success_available)

attribute [local aesop safe apply] available_witness

theorem victim_succeeds_iff_available_slot (c : VramHotCache) :
    victim c ≠ MISS ↔ ∃ j < c.ring, (c.slots (c.pinned+j)).slot_batch ≠ c.batch := by
      constructor
      · intro h
        exact TundraAudit.QuantCache.available_witness ‹_› ‹_›
      · intro h h1
        obtain ⟨j, hw⟩ := h
        obtain ⟨hwa, hwb⟩ := hw
        apply TundraAudit.QuantCache.found_when_available <;> assumption

/-! The pre-pass invariant is stable through later publications. A publish
is at an unprotected slot and installs both the new key and its stamp.
Reference-bit clearing on other slots never changes either field. -/
abbrev publish (c : VramHotCache) (p : ℕ) (key : ℤ) : VramHotCache :=
  { c with slots := fun i => if i = p then ⟨key, true, c.batch⟩ else c.slots i }

abbrev retainsBatch (c d : VramHotCache) :=
  d.batch = c.batch ∧ ∀ i, (c.slots i).slot_batch = c.batch →
    (d.slots i).slot_batch = d.batch ∧ (d.slots i).key = (c.slots i).key

theorem publish_retains_batch (c : VramHotCache) (p : ℕ) (key : ℤ)
    (h : (c.slots p).slot_batch ≠ c.batch) : retainsBatch c (publish c p key) := by
      (
        have c_1 := c.valid_hand
        aesop (add safe TundraAudit.QuantCache.success_available)
      )

theorem retains_batch_trans (a b c : VramHotCache) (hab : retainsBatch a b) (hbc : retainsBatch b c) :
    retainsBatch a c := by grind (splits := 4) (ematch := 3)

theorem published_slot_protected (c : VramHotCache) (p : ℕ) (key : ℤ) :
    ((publish c p key).slots p).slot_batch = c.batch ∧
    ((publish c p key).slots p).referenced = true := by
      refine ⟨?_, ?_⟩
      · norm_num
      · norm_num

-- The two passes read the same slot. A first-pass skip due to a reference
-- clears exactly that flag. A batch-protected slot is left untouched.
abbrev secondChance (batch : ℕ) (s : Slot) :=
  if s.slot_batch = batch then s else {s with referenced := false}

theorem second_chance_preserves_stamp (batch : ℕ) (s : Slot) :
    (secondChance batch s).slot_batch = s.slot_batch ∧ (secondChance batch s).key = s.key := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

theorem second_chance_clears (batch : ℕ) (s : Slot) (h : s.slot_batch ≠ batch) :
    (secondChance batch s).referenced = false := by grind (splits := 4) (ematch := 3)

end TundraAudit.QuantCache
