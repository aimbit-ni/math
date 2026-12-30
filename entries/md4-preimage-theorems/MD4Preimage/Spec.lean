-- SPDX-License-Identifier: MIT
import Mathlib.Tactic

/-!
# `MD4Preimage.Spec`

RFC 1320 MD4 specification, `IV_std` identities, Appendix A.5 test vectors, and step/window algebra.
-/

namespace MD4Preimage

/-! ## 1. 32-Bit Word Primitives and RFC 1320 MD4 Specification -/

/-- All-ones 32-bit word (`-1` in `Z / 2^32 Z`). -/
def neg1 : BitVec 32 := 0xffffffff#32

def rotl32 (x : BitVec 32) (s : Nat) : BitVec 32 := x.rotateLeft s
def rotr32 (x : BitVec 32) (s : Nat) : BitVec 32 := x.rotateRight s

def IF (x y z : BitVec 32) : BitVec 32 := (x &&& y) ||| (~~~x &&& z)
def MAJ (x y z : BitVec 32) : BitVec 32 := (x &&& y) ||| (x &&& z) ||| (y &&& z)
def XOR3 (x y z : BitVec 32) : BitVec 32 := x ^^^ y ^^^ z

def K2 : BitVec 32 := 0x5a827999#32
def K3 : BitVec 32 := 0x6ed9eba1#32

/-- 128-bit MD4 chaining state `(A, B, C, D)`. -/
structure State where
  A : BitVec 32
  B : BitVec 32
  C : BitVec 32
  D : BitVec 32
  deriving DecidableEq, Repr

/-- Standard RFC 1320 initialization vector `IV_std`. -/
def IV_std : State :=
  ⟨0x67452301#32, 0xefcdab89#32, 0x98badcfe#32, 0x10325476#32⟩

/-- 512-bit message block `(M_0, ..., M_15)`. -/
abbrev Block := Fin 16 → BitVec 32

def Block.set (M : Block) (idx : Fin 16) (v : BitVec 32) : Block :=
  fun i => if i = idx then v else M i

/-- 4-register sliding `Q`-window `(Q_{i-4}, Q_{i-3}, Q_{i-2}, Q_{i-1})`. -/
structure QWin where
  qm4 : BitVec 32
  qm3 : BitVec 32
  qm2 : BitVec 32
  qm1 : BitVec 32
  deriving DecidableEq, Repr

/-- Initial `Q`-window `(Q_{-4}, Q_{-3}, Q_{-2}, Q_{-1}) = (A_0, D_0, C_0, B_0)`. -/
def QWin.ofIV (iv : State) : QWin := ⟨iv.A, iv.D, iv.C, iv.B⟩

def stepFn (i : Nat) : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 :=
  if i < 16 then IF else if i < 32 then MAJ else XOR3

def stepK (i : Nat) : BitVec 32 :=
  if i < 16 then 0#32 else if i < 32 then K2 else K3

def stepS (i : Nat) : Nat :=
  if i < 16 then
    match i % 4 with | 0 => 3 | 1 => 7 | 2 => 11 | _ => 19
  else if i < 32 then
    match i % 4 with | 0 => 3 | 1 => 5 | 2 => 9 | _ => 13
  else
    match i % 4 with | 0 => 3 | 1 => 9 | 2 => 11 | _ => 15

def r3Schedule : List Nat := [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]

def stepGIdx (i : Nat) : Nat :=
  if i < 16 then i
  else if i < 32 then 4 * (i % 4) + (i - 16) / 4
  else r3Schedule.getD (i - 32) 0

def stepG (i : Nat) : Fin 16 :=
  ⟨stepGIdx i % 16, Nat.mod_lt _ (by decide)⟩

/-- Message-word isolation `phi_i(Q_{i-4}, Q_{i-3}, Q_{i-2}, Q_{i-1}, Q_i)` (Eq. 2). -/
def phi (i : Nat) (q4 q3 q2 q1 q0 : BitVec 32) : BitVec 32 :=
  rotr32 q0 (stepS i) - q4 - stepFn i q1 q2 q3 - stepK i

/-- Single forward MD4 step output `Q_i` (Eq. 1). -/
def stepQ (i : Nat) (w : QWin) (m : BitVec 32) : BitVec 32 :=
  rotl32 (w.qm4 + stepFn i w.qm1 w.qm2 w.qm3 + m + stepK i) (stepS i)

def stepFwd (i : Nat) (w : QWin) (M : Block) : QWin :=
  ⟨w.qm3, w.qm2, w.qm1, stepQ i w (M (stepG i))⟩

def stepBwd (i : Nat) (wAfter : QWin) (M : Block) : QWin :=
  let qOld := rotr32 wAfter.qm1 (stepS i) -
    stepFn i wAfter.qm2 wAfter.qm3 wAfter.qm4 - M (stepG i) - stepK i
  ⟨qOld, wAfter.qm4, wAfter.qm3, wAfter.qm2⟩

def runFwd (start : Nat) : Nat → QWin → Block → QWin
  | 0, w, _ => w
  | k + 1, w, M => stepFwd (start + k) (runFwd start k w M) M

def peelBwd (start : Nat) : Nat → QWin → Block → QWin
  | 0, w, _ => w
  | k + 1, w, M => peelBwd start k (stepBwd (start + k) w M) M

/-- Output digest under `dm = false` (without feed-forward) or `dm = true` (Davies-Meyer). -/
def outState (dm : Bool) (N : Nat) (iv : State) (w : QWin) : State :=
  if dm then
    ⟨w.qm4 + iv.A, w.qm1 + iv.B, w.qm2 + iv.C, w.qm3 + iv.D⟩
  else
    match N % 4 with
    | 0 => ⟨w.qm4, w.qm1, w.qm2, w.qm3⟩
    | 1 => ⟨w.qm1, w.qm2, w.qm3, w.qm4⟩
    | 2 => ⟨w.qm2, w.qm3, w.qm4, w.qm1⟩
    | _ => ⟨w.qm3, w.qm4, w.qm1, w.qm2⟩

/-- Inverse terminal `Q`-window `(Q_{N-4}, Q_{N-3}, Q_{N-2}, Q_{N-1})` fixed by `(iv, T)`. -/
def termWin (dm : Bool) (N : Nat) (iv T : State) : QWin :=
  if dm then
    ⟨T.A - iv.A, T.D - iv.D, T.C - iv.C, T.B - iv.B⟩
  else
    match N % 4 with
    | 0 => ⟨T.A, T.D, T.C, T.B⟩
    | 1 => ⟨T.D, T.C, T.B, T.A⟩
    | 2 => ⟨T.C, T.B, T.A, T.D⟩
    | _ => ⟨T.B, T.A, T.D, T.C⟩

/-- Step-reduced `N`-step MD4 compression function (`dm = false` no-FF, `dm = true` DM). -/
def md4Compress (N : Nat) (dm : Bool) (iv : State) (M : Block) : State :=
  outState dm N iv (runFwd 0 N (QWin.ofIV iv) M)

/-! ### Little-Endian Byte Packing and Full RFC 1320 Length Padding -/

def packLE32 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  (BitVec.ofNat 32 b0.toNat) |||
  ((BitVec.ofNat 32 b1.toNat) <<< 8) |||
  ((BitVec.ofNat 32 b2.toNat) <<< 16) |||
  ((BitVec.ofNat 32 b3.toNat) <<< 24)

def unpackLE32 (w : BitVec 32) : List UInt8 :=
  [ UInt8.ofNat (w.toNat % 256),
    UInt8.ofNat ((w.toNat / 256) % 256),
    UInt8.ofNat ((w.toNat / 65536) % 256),
    UInt8.ofNat ((w.toNat / 16777216) % 256) ]

def unpackLE32Low3 (w : BitVec 32) : List UInt8 :=
  [ UInt8.ofNat (w.toNat % 256),
    UInt8.ofNat ((w.toNat / 256) % 256),
    UInt8.ofNat ((w.toNat / 65536) % 256) ]

def unpackLE64 (n : Nat) : List UInt8 :=
  (List.range 8).map (fun k => UInt8.ofNat ((n / (256 ^ k)) % 256))

def blockToBytes64 (M : Block) : List UInt8 :=
  ((List.range 16).map (fun i =>
    unpackLE32 (M ⟨i % 16, Nat.mod_lt _ (by decide)⟩))).flatten

def blockToBytes55 (M : Block) : List UInt8 :=
  (((List.range 13).map (fun i =>
    unpackLE32 (M ⟨i % 16, Nat.mod_lt _ (by decide)⟩))).flatten) ++
  unpackLE32Low3 (M ⟨13, by decide⟩)

def bytes64ToBlock (bs : List UInt8) : Block :=
  fun i =>
    let off := 4 * i.val
    packLE32 (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)

def chunkBlocks : Nat → List UInt8 → List Block
  | 0, _ => []
  | k + 1, bs =>
    if bs.isEmpty then []
    else bytes64ToBlock (bs.take 64) :: chunkBlocks k (bs.drop 64)

def rfc1320Pad (msg : List UInt8) : List UInt8 :=
  let mlen := msg.length
  let padZeros := (120 - (mlen + 1) % 64) % 64
  msg ++ [0x80] ++ List.replicate padZeros 0 ++ unpackLE64 (8 * mlen)

/-- Full RFC 1320 padded `N`-step MD4 hash function on arbitrary byte strings. -/
def md4Padded (N : Nat) (msg : List UInt8) : State :=
  let padded := rfc1320Pad msg
  (chunkBlocks (padded.length / 64) padded).foldl (md4Compress N true) IV_std

def asciiBytes (s : String) : List UInt8 := s.toUTF8.toList

theorem rotr_rotl (x : BitVec 32) (s : Nat) : rotr32 (rotl32 x s) s = x := by grind [MD4Preimage.rotr32, MD4Preimage.rotl32]
theorem rotl_rotr (x : BitVec 32) (s : Nat) : rotl32 (rotr32 x s) s = x := by grind [MD4Preimage.rotr32, MD4Preimage.rotl32]

theorem IF_zero (y z : BitVec 32) : IF 0#32 y z = z := by
  simp only [MD4Preimage.IF] at *
  (ext i hi; simp +zetaDelta only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not] at *; first | grind | decide)
theorem IF_neg1 (y z : BitVec 32) : IF neg1 y z = y := by grind [MD4Preimage.IF, MD4Preimage.neg1]
theorem IF_eq_yz (x y : BitVec 32) : IF x y y = y := by
  (
    simp only [MD4Preimage.IF] at *
    (ext i hi; simp +zetaDelta only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not] at *; first | grind | decide)
  )
theorem IF_eq_xy (x z : BitVec 32) : IF x x z = x ||| z := by
  (
    simp only [MD4Preimage.IF] at *
    (ext i hi; simp +zetaDelta only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not] at *; first | grind | decide)
  )
theorem IF_neg1_zero (x : BitVec 32) : IF x neg1 0#32 = x := by
  simp only [MD4Preimage.IF] at *
  simp at *
  ext x1
  rename_i hi
  simp at *
  intro h
  apply BitVec.getElem_allOnes
theorem IF_zero_right (x y : BitVec 32) : IF x y 0#32 = x &&& y := by
  (
    simp only [MD4Preimage.IF] at *
    (ext i hi; simp +zetaDelta only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not] at *; first | grind | decide)
  )
theorem IF_submask_neg1 (q c : BitVec 32) (h : (q &&& ~~~c) = 0#32) : IF q c neg1 = neg1 := by
  simp only [MD4Preimage.IF]
  ext x1
  rename_i hi
  grind [MD4Preimage.neg1, BitVec.not_and_self, BitVec.not_or, BitVec.and_or_distrib_left]
theorem IF_bit6_zero (q : BitVec 32) (h : (q &&& 0x40#32) = 0#32) :
    IF 0xffffffbf#32 0#32 q = 0#32 := by
      (
        simp only [MD4Preimage.IF]
        ext x1
        rename_i hi
        grind [MD4Preimage.neg1, BitVec.not_and_self, BitVec.not_or, BitVec.and_or_distrib_left]
      )
theorem MAJ_cc (c u : BitVec 32) : MAJ c c u = c := by grind [MD4Preimage.MAJ]
theorem MAJ_cbc (c u : BitVec 32) : MAJ c u c = c := by grind [MD4Preimage.MAJ]
theorem MAJ_ucc (u c : BitVec 32) : MAJ u c c = c := by grind [MD4Preimage.MAJ]
theorem XOR3_ucc (u c : BitVec 32) : XOR3 u c c = u := by grind [MD4Preimage.XOR3]

theorem iv_std_props :
    IV_std.A + IV_std.C = neg1 ∧
    IV_std.B + IV_std.D = neg1 ∧
    IV_std.D = ~~~IV_std.B ∧
    (IV_std.B ||| IV_std.C) = neg1 ∧
    IF IV_std.B IV_std.C IV_std.D = IV_std.C := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · rfl
          · refine ⟨?_, ?_⟩
            · rfl
            · rfl

theorem rfc1320_v1 : md4Padded 48 (asciiBytes "") =
    ⟨0xe0cfd631#32, 0x31e96ad1#32, 0xd7593cb7#32, 0xc089c0e0#32⟩ := by (decide +kernel)
theorem rfc1320_v2 : md4Padded 48 (asciiBytes "a") =
    ⟨0xb32ce5bd#32, 0x463ee31d#32, 0xfb055e24#32, 0x24fbd6db#32⟩ := by (decide +kernel)
theorem rfc1320_v3 : md4Padded 48 (asciiBytes "abc") =
    ⟨0x7a0148a4#32, 0x52d821af#32, 0xe80ac15f#32, 0x9d72a67a#32⟩ := by (decide +kernel)
theorem rfc1320_v4 : md4Padded 48 (asciiBytes "message digest") =
    ⟨0x810a13d9#32, 0xe89f5464#32, 0x06488718#32, 0x4b01c7e1#32⟩ := by (decide +kernel)
theorem rfc1320_v5 : md4Padded 48 (asciiBytes "abcdefghijklmnopqrstuvwxyz") =
    ⟨0x301c9ed7#32, 0xcdbba58a#32, 0x63eda8ee#32, 0xa92d41df#32⟩ := by (decide +kernel)
theorem rfc1320_v6 : md4Padded 48 (asciiBytes "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789") =
    ⟨0x82853f04#32, 0x35db41f2#32, 0xe127e61c#32, 0xe4f0e753#32⟩ := by (decide +kernel)
theorem rfc1320_v7 : md4Padded 48 (asciiBytes "12345678901234567890123456789012345678901234567890123456789012345678901234567890") =
    ⟨0xdc4d3be3#32, 0x19f2389c#32, 0x167b3e9c#32, 0x3605cc4f#32⟩ := by (decide +kernel)

/-- Section 2.1 `IV_std` identities and RFC 1320 Appendix A.5 48-step conformance (7/7 vectors). -/
theorem rfc1320_spec_and_iv_std_conformance :
    IV_std.A + IV_std.C = neg1 ∧
    IV_std.B + IV_std.D = neg1 ∧
    IV_std.D = ~~~IV_std.B ∧
    (IV_std.B ||| IV_std.C) = neg1 ∧
    IF IV_std.B IV_std.C IV_std.D = IV_std.C ∧
    md4Padded 48 (asciiBytes "") =
      ⟨0xe0cfd631#32, 0x31e96ad1#32, 0xd7593cb7#32, 0xc089c0e0#32⟩ ∧
    md4Padded 48 (asciiBytes "a") =
      ⟨0xb32ce5bd#32, 0x463ee31d#32, 0xfb055e24#32, 0x24fbd6db#32⟩ ∧
    md4Padded 48 (asciiBytes "abc") =
      ⟨0x7a0148a4#32, 0x52d821af#32, 0xe80ac15f#32, 0x9d72a67a#32⟩ ∧
    md4Padded 48 (asciiBytes "message digest") =
      ⟨0x810a13d9#32, 0xe89f5464#32, 0x06488718#32, 0x4b01c7e1#32⟩ ∧
    md4Padded 48 (asciiBytes "abcdefghijklmnopqrstuvwxyz") =
      ⟨0x301c9ed7#32, 0xcdbba58a#32, 0x63eda8ee#32, 0xa92d41df#32⟩ ∧
    md4Padded 48 (asciiBytes "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789") =
      ⟨0x82853f04#32, 0x35db41f2#32, 0xe127e61c#32, 0xe4f0e753#32⟩ ∧
    md4Padded 48 (asciiBytes "12345678901234567890123456789012345678901234567890123456789012345678901234567890") =
      ⟨0xdc4d3be3#32, 0x19f2389c#32, 0x167b3e9c#32, 0x3605cc4f#32⟩ := by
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
                  · (decide +kernel)
                  · refine ⟨?_, ?_⟩
                    · (decide +kernel)
                    · refine ⟨?_, ?_⟩
                      · (decide +kernel)
                      · refine ⟨?_, ?_⟩
                        · (decide +kernel)
                        · refine ⟨?_, ?_⟩
                          · (decide +kernel)
                          · refine ⟨?_, ?_⟩
                            · (decide +kernel)
                            · (decide +kernel)


/-! ### Shared Step, Window, and Message-Schedule Algebra -/
theorem rotl32_zero (s : Nat) : rotl32 0#32 s = 0#32 := by grind [MD4Preimage.rotl32]
theorem rotr32_zero (s : Nat) : rotr32 0#32 s = 0#32 := by grind [MD4Preimage.rotr32]
theorem rotl32_neg1 (s : Nat) : rotl32 neg1 s = neg1 := by (have _hk : s % 32 < 32 := Nat.mod_lt s (by decide); dsimp [MD4Preimage.rotl32, MD4Preimage.rotr32, BitVec.rotateLeft, BitVec.rotateRight]; generalize s % 32 = _k at _hk ⊢; interval_cases _k <;> decide)
theorem rotr32_neg1 (s : Nat) : rotr32 neg1 s = neg1 := by (have _hk : s % 32 < 32 := Nat.mod_lt s (by decide); dsimp [MD4Preimage.rotl32, MD4Preimage.rotr32, BitVec.rotateLeft, BitVec.rotateRight]; generalize s % 32 = _k at _hk ⊢; interval_cases _k <;> decide)

theorem bv_step_add_phi (q4 f r k : BitVec 32) : q4 + f + (r - q4 - f - k) + k = r := by grind (splits := 4) (ematch := 3)
theorem bv_phi_sub_step (q4 f m k : BitVec 32) : (q4 + f + m + k) - q4 - f - k = m := by grind (splits := 4) (ematch := 3)
theorem bv_bwd_sub_step (q4 f m k : BitVec 32) : (q4 + f + m + k) - f - m - k = q4 := by grind (splits := 4) (ematch := 3)
theorem bv_step_add_bwd (r f m k : BitVec 32) : (r - f - m - k) + f + m + k = r := by grind (splits := 4) (ematch := 3)

theorem bv_add_neg1_sub2 (a f : BitVec 32) : a + f + (neg1 - a - f) + 0#32 = neg1 := by (try dsimp [MD4Preimage.neg1] at *; bv_omega)
theorem bv_add_zero_sub2 (d b : BitVec 32) : d + b + (0#32 - d - b) + 0#32 = 0#32 := by grind (splits := 4) (ematch := 3)
theorem bv_add_neg1_col3 (q m : BitVec 32) : q + neg1 + m + 0#32 = q - 1#32 + m := by (try dsimp [MD4Preimage.neg1] at *; bv_omega)
theorem bv_add_n1_0_r1 (r : BitVec 32) : neg1 + 0#32 + (r + 1#32) + 0#32 = r := by (try dsimp [MD4Preimage.neg1] at *; bv_omega)
theorem bv_add_r_sub2 (a f r : BitVec 32) : a + f + (r - a - f) + 0#32 = r := by grind (splits := 4) (ematch := 3)
theorem bv_add_b_0_n1_sub (b : BitVec 32) : b + 0#32 + (neg1 - b) + 0#32 = neg1 := by (try dsimp [MD4Preimage.neg1] at *; bv_omega)
theorem bv_pad40_col1 (r m : BitVec 32) : (r + 1#32 - m) + neg1 + m + 0#32 = r := by (try dsimp [MD4Preimage.neg1] at *; bv_omega)
theorem bv_pad40_step13 (r c m : BitVec 32) : (r - c - m) + c + m + 0#32 = r := by grind (splits := 4) (ematch := 3)
theorem bv_n39_s16 (q r m k : BitVec 32) : q + (r - q - m - k) + m + k = r := by grind (splits := 4) (ematch := 3)
theorem bv_n39_s17 (r m k f : BitVec 32) : (r - m - k - f) + f + m + k = r := by grind (splits := 4) (ematch := 3)
theorem bv_n39_s35 (q f r k : BitVec 32) : q + f + (r - f - q - k) + k = r := by grind (splits := 4) (ematch := 3)

theorem bv_c_n1_0_1 : neg1 + 0#32 + 1#32 + 0#32 = 0#32 := by rfl
theorem bv_c_0_0_n1 : 0#32 + 0#32 + neg1 + 0#32 = neg1 := by rfl
theorem bv_c_0_n1_1 : 0#32 + neg1 + 1#32 + 0#32 = 0#32 := by rfl
theorem bv_c_n1_n1_1 : neg1 + neg1 + 1#32 + 0#32 = neg1 := by rfl
theorem bv_c_n1_0_0 : neg1 + 0#32 + 0#32 + 0#32 = neg1 := by rfl
theorem bv_c_pad40_14 : 0#32 + neg1 + 440#32 + 0#32 = 439#32 := by rfl
theorem bv_c_pad45_13 : neg1 + neg1 + 0x80000001#32 + 0#32 = 0x7fffffff#32 := by rfl
theorem bv_c_pad45_14 : neg1 + 0#32 + 952#32 + 0#32 = 951#32 := by rfl

theorem Block.set_same (M : Block) (idx : Fin 16) (v : BitVec 32) :
    (M.set idx v) idx = v := by (dsimp [MD4Preimage.Block.set]; simp_all)

theorem Block.set_other (M : Block) (idx i : Fin 16) (v : BitVec 32) (h : i ≠ idx) :
    (M.set idx v) i = M i := by (dsimp [MD4Preimage.Block.set]; simp_all)

theorem set3_other (M : Block) (i1 i2 i3 j : Fin 16) (v1 v2 v3 : BitVec 32)
    (h : j ≠ i1 ∧ j ≠ i2 ∧ j ≠ i3) :
    (((M.set i1 v1).set i2 v2).set i3 v3) j = M j := by
      obtain ⟨ha, hb⟩ := h
      obtain ⟨hba, hbb⟩ := hb
      (dsimp [MD4Preimage.Block.set]; simp_all)

theorem set4_other (M : Block) (i1 i2 i3 i4 j : Fin 16) (v1 v2 v3 v4 : BitVec 32)
    (h : j ≠ i1 ∧ j ≠ i2 ∧ j ≠ i3 ∧ j ≠ i4) :
    ((((M.set i1 v1).set i2 v2).set i3 v3).set i4 v4) j = M j := by
      obtain ⟨ha, hb⟩ := h
      obtain ⟨hba, hbb⟩ := hb
      obtain ⟨hbba, hbbb⟩ := hbb
      (dsimp [MD4Preimage.Block.set]; simp_all)

theorem stepQ_phi (i : Nat) (w : QWin) (q0 : BitVec 32) :
    stepQ i w (phi i w.qm4 w.qm3 w.qm2 w.qm1 q0) = q0 := by (dsimp [MD4Preimage.stepQ, MD4Preimage.phi]; rw [MD4Preimage.bv_step_add_phi, MD4Preimage.rotl_rotr])

theorem phi_stepQ (i : Nat) (w : QWin) (m : BitVec 32) :
    phi i w.qm4 w.qm3 w.qm2 w.qm1 (stepQ i w m) = m := by (dsimp [MD4Preimage.stepQ, MD4Preimage.phi]; rw [MD4Preimage.rotr_rotl, MD4Preimage.bv_phi_sub_step])

theorem stepQ_eq_iff_phi (i : Nat) (w : QWin) (m q0 : BitVec 32) :
    stepQ i w m = q0 ↔ m = phi i w.qm4 w.qm3 w.qm2 w.qm1 q0 := by
      constructor
      · intro h
        subst h
        (dsimp [MD4Preimage.stepQ, MD4Preimage.phi]; rw [MD4Preimage.rotr_rotl, MD4Preimage.bv_phi_sub_step])
      · intro h
        subst h
        (dsimp [MD4Preimage.stepQ, MD4Preimage.phi]; rw [MD4Preimage.bv_step_add_phi, MD4Preimage.rotl_rotr])

theorem stepBwd_stepFwd (i : Nat) (w : QWin) (M : Block) :
    stepBwd i (stepFwd i w M) M = w := by (cases w; dsimp [MD4Preimage.stepFwd, MD4Preimage.stepBwd, MD4Preimage.stepQ]; rw [MD4Preimage.rotr_rotl, MD4Preimage.bv_bwd_sub_step])

theorem stepFwd_stepBwd (i : Nat) (w : QWin) (M : Block) :
    stepFwd i (stepBwd i w M) M = w := by (cases w; dsimp [MD4Preimage.stepFwd, MD4Preimage.stepBwd, MD4Preimage.stepQ]; rw [MD4Preimage.bv_step_add_bwd, MD4Preimage.rotl_rotr])

theorem runFwd_peelBwd (start k : Nat) (w : QWin) (M : Block) :
    runFwd start k (peelBwd start k w M) M = w := by (induction' k with k ih generalizing w; (next => rfl); (next => dsimp [MD4Preimage.runFwd, MD4Preimage.peelBwd]; rw [ih, MD4Preimage.stepFwd_stepBwd]))

theorem peelBwd_runFwd (start k : Nat) (w : QWin) (M : Block) :
    peelBwd start k (runFwd start k w M) M = w := by (induction' k with k ih generalizing w; (next => rfl); (next => dsimp [MD4Preimage.runFwd, MD4Preimage.peelBwd]; rw [MD4Preimage.stepBwd_stepFwd, ih]))

theorem runFwd_inj (start k : Nat) (w1 w2 : QWin) (M : Block) :
    runFwd start k w1 M = runFwd start k w2 M ↔ w1 = w2 := by
      constructor
      · intro h
        ((have _h := congrArg (fun z => MD4Preimage.peelBwd start k z M) h; simpa only [MD4Preimage.peelBwd_runFwd] using _h))
      · intro h
        subst h
        rfl

theorem runFwd_add (start k1 k2 : Nat) (w : QWin) (M : Block) :
    runFwd start (k1 + k2) w M = runFwd (start + k1) k2 (runFwd start k1 w M) M := by (induction' k2 with k2 ih; (next => rfl); (next => rw [Nat.add_succ]; dsimp [MD4Preimage.runFwd]; rw [ih, Nat.add_assoc]))

theorem runFwd_split16 (N : Nat) (hN : 16 ≤ N) (w : QWin) (M : Block) :
    runFwd 0 N w M = runFwd 16 (N - 16) (stepFwd 15 (runFwd 0 15 w M) M) M := by
      (have _hs : N = 16 + (N - 16) := (by omega); conv_lhs => rw [_hs]; rw [MD4Preimage.runFwd_add 0 16 (N - 16)]; rfl)
      rfl

theorem stepFwd_congr (i : Nat) (w : QWin) (M1 M2 : Block)
    (h : M1 (stepG i) = M2 (stepG i)) :
    stepFwd i w M1 = stepFwd i w M2 := by ((dsimp [MD4Preimage.stepFwd]; rw [h]))

theorem runFwd_congr (start k : Nat) (w : QWin) (M1 M2 : Block)
    (h : ∀ j, j < k → M1 (stepG (start + j)) = M2 (stepG (start + j))) :
    runFwd start k w M1 = runFwd start k w M2 := by ((induction' k with k ih; (next => rfl); (next => dsimp [MD4Preimage.runFwd]; have _hc := MD4Preimage.stepFwd_congr (start + k) (MD4Preimage.runFwd start k w M2) M1 M2 (h k (by omega)); rw [ih (fun j hj => h j (by omega)), _hc])))

theorem outState_termWin (dm : Bool) (N : Nat) (iv T : State) :
    outState dm N iv (termWin dm N iv T) = T := by (cases dm <;> cases T <;> cases iv; (next => dsimp [MD4Preimage.outState, MD4Preimage.termWin]; have _hm : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := (by omega); rcases _hm with _h | _h | _h | _h <;> simp [_h]); (next => dsimp [MD4Preimage.outState, MD4Preimage.termWin]; congr 1 <;> bv_omega))

theorem termWin_outState (dm : Bool) (N : Nat) (iv : State) (w : QWin) :
    termWin dm N iv (outState dm N iv w) = w := by (cases dm <;> cases w <;> cases iv; (next => dsimp [MD4Preimage.outState, MD4Preimage.termWin]; have _hm : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := (by omega); rcases _hm with _h | _h | _h | _h <;> simp [_h]); (next => dsimp [MD4Preimage.outState, MD4Preimage.termWin]; congr 1 <;> bv_omega))

theorem md4Compress_eq_iff (N : Nat) (dm : Bool) (iv T : State) (M : Block) :
    md4Compress N dm iv M = T ↔ runFwd 0 N (QWin.ofIV iv) M = termWin dm N iv T := by
      constructor
      · intro h
        subst h
        induction' N with N ih
        · grind [MD4Preimage.runFwd, MD4Preimage.QWin.ofIV, MD4Preimage.termWin, MD4Preimage.md4Compress, MD4Preimage.termWin_outState]
        · grind [MD4Preimage.runFwd, MD4Preimage.QWin.ofIV, MD4Preimage.termWin, MD4Preimage.md4Compress, MD4Preimage.termWin_outState]
      · intro h
        ((dsimp [MD4Preimage.md4Compress]; rw [h, MD4Preimage.outState_termWin]))

theorem sched_0_13_not_13_15 :
    ∀ j, j < 13 → stepG j ≠ ⟨13, by decide⟩ ∧ stepG j ≠ ⟨14, by decide⟩ ∧ stepG j ≠ ⟨15, by decide⟩ := by
      intro j
      intro h
      refine ⟨?_, ?_⟩
      · intro h1
        ((interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
      · refine ⟨?_, ?_⟩
        · intro h1
          ((interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
        · intro h1
          ((interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))

theorem sched_16_28_not_col3 :
    ∀ j, j < 12 → stepG (16 + j) ≠ ⟨3, by decide⟩ ∧ stepG (16 + j) ≠ ⟨7, by decide⟩ ∧
      stepG (16 + j) ≠ ⟨11, by decide⟩ ∧ stepG (16 + j) ≠ ⟨15, by decide⟩ := by
        intro j
        intro h
        refine ⟨?_, ?_⟩
        · intro h1
          (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
        · refine ⟨?_, ?_⟩
          · intro h1
            (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
          · refine ⟨?_, ?_⟩
            · intro h1
              (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
            · intro h1
              (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))

theorem sched_32_44_not_col3 :
    ∀ j, j < 12 → stepG (32 + j) ≠ ⟨3, by decide⟩ ∧ stepG (32 + j) ≠ ⟨7, by decide⟩ ∧
      stepG (32 + j) ≠ ⟨11, by decide⟩ ∧ stepG (32 + j) ≠ ⟨15, by decide⟩ := by
        intro j
        intro h
        refine ⟨?_, ?_⟩
        · intro h1
          (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
        · refine ⟨?_, ?_⟩
          · intro h1
            (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
          · refine ⟨?_, ?_⟩
            · intro h1
              (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
            · intro h1
              (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))

theorem sched_16_20_not_col1 :
    ∀ j, j < 4 → stepG (16 + j) ≠ ⟨1, by decide⟩ ∧ stepG (16 + j) ≠ ⟨5, by decide⟩ ∧
      stepG (16 + j) ≠ ⟨9, by decide⟩ ∧ stepG (16 + j) ≠ ⟨13, by decide⟩ := by
        intro j
        intro h
        refine ⟨?_, ?_⟩
        · intro h1
          (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
        · refine ⟨?_, ?_⟩
          · intro h1
            (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
          · refine ⟨?_, ?_⟩
            · intro h1
              (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
            · intro h1
              (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))

theorem sched_24_40_not_col1 :
    ∀ j, j < 16 → stepG (24 + j) ≠ ⟨1, by decide⟩ ∧ stepG (24 + j) ≠ ⟨5, by decide⟩ ∧
      stepG (24 + j) ≠ ⟨9, by decide⟩ ∧ stepG (24 + j) ≠ ⟨13, by decide⟩ := by
        intro j
        intro h
        refine ⟨?_, ?_⟩
        · intro h1
          (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
        · refine ⟨?_, ?_⟩
          · intro h1
            (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
          · refine ⟨?_, ?_⟩
            · intro h1
              (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))
            · intro h1
              (first | (interval_cases j <;> decide) | (interval_cases j <;> simp_all [MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule]))

theorem runFwd_13_3_phi (w : QWin) (Q13 Y Q15 : BitVec 32) (M : Block)
    (h13 : M ⟨13, by decide⟩ = phi 13 w.qm4 w.qm3 w.qm2 w.qm1 Q13)
    (h14 : M ⟨14, by decide⟩ = phi 14 w.qm3 w.qm2 w.qm1 Q13 Y)
    (h15 : M ⟨15, by decide⟩ = phi 15 w.qm2 w.qm1 Q13 Y Q15) :
    runFwd 13 3 w M = ⟨w.qm1, Q13, Y, Q15⟩ := by (dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, List.getD, Option.getD]; (try simp only [Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, ↓reduceIte] at h13 h14 h15 ⊢); rw [h13, MD4Preimage.stepQ_phi]; (try dsimp (config := { zeta := false, zetaDelta := false }) only); rw [h14, MD4Preimage.stepQ_phi]; (try dsimp (config := { zeta := false, zetaDelta := false }) only); rw [h15, MD4Preimage.stepQ_phi]; (try dsimp (config := { zeta := false, zetaDelta := false }) only); (try rfl); done)

theorem runFwd_28_4_phi (w wEnd : QWin) (M : Block)
    (h3  : M ⟨3,  by decide⟩ = phi 28 w.qm4 w.qm3 w.qm2 w.qm1 wEnd.qm4)
    (h7  : M ⟨7,  by decide⟩ = phi 29 w.qm3 w.qm2 w.qm1 wEnd.qm4 wEnd.qm3)
    (h11 : M ⟨11, by decide⟩ = phi 30 w.qm2 w.qm1 wEnd.qm4 wEnd.qm3 wEnd.qm2)
    (h15 : M ⟨15, by decide⟩ = phi 31 w.qm1 wEnd.qm4 wEnd.qm3 wEnd.qm2 wEnd.qm1) :
    runFwd 28 4 w M = wEnd := by (dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, List.getD, Option.getD]; (try simp only [Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, ↓reduceIte] at h3 h7 h11 h15 ⊢); rw [h3, MD4Preimage.stepQ_phi]; (try dsimp (config := { zeta := false, zetaDelta := false }) only); rw [h7, MD4Preimage.stepQ_phi]; (try dsimp (config := { zeta := false, zetaDelta := false }) only); rw [h11, MD4Preimage.stepQ_phi]; (try dsimp (config := { zeta := false, zetaDelta := false }) only); rw [h15, MD4Preimage.stepQ_phi]; (try dsimp (config := { zeta := false, zetaDelta := false }) only); (try cases wEnd); (try rfl); done)

theorem runFwd_20_4_phi (w wEnd : QWin) (M : Block)
    (h1  : M ⟨1,  by decide⟩ = phi 20 w.qm4 w.qm3 w.qm2 w.qm1 wEnd.qm4)
    (h5  : M ⟨5,  by decide⟩ = phi 21 w.qm3 w.qm2 w.qm1 wEnd.qm4 wEnd.qm3)
    (h9  : M ⟨9,  by decide⟩ = phi 22 w.qm2 w.qm1 wEnd.qm4 wEnd.qm3 wEnd.qm2)
    (h13 : M ⟨13, by decide⟩ = phi 23 w.qm1 wEnd.qm4 wEnd.qm3 wEnd.qm2 wEnd.qm1) :
    runFwd 20 4 w M = wEnd := by (dsimp only [MD4Preimage.runFwd, MD4Preimage.stepFwd, MD4Preimage.stepG, MD4Preimage.stepGIdx, MD4Preimage.r3Schedule, List.getD, Option.getD]; (try simp only [Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, ↓reduceIte] at h1 h5 h9 h13 ⊢); rw [h1, MD4Preimage.stepQ_phi]; (try dsimp (config := { zeta := false, zetaDelta := false }) only); rw [h5, MD4Preimage.stepQ_phi]; (try dsimp (config := { zeta := false, zetaDelta := false }) only); rw [h9, MD4Preimage.stepQ_phi]; (try dsimp (config := { zeta := false, zetaDelta := false }) only); rw [h13, MD4Preimage.stepQ_phi]; (try dsimp (config := { zeta := false, zetaDelta := false }) only); (try cases wEnd); (try rfl); done)

end MD4Preimage
