-- SPDX-License-Identifier: MIT
namespace PtxSim.Formal.Arith

-- Part 1. detail::shuffle against PTX shfl.sync.
-- i is the lane, arg the raw 32-bit operand, width a power-of-two sub-warp.

def subWarps : List Nat := [1, 2, 4, 8, 16, 32]
def segBase (i width : Nat) : Nat := i - i % width

def shflIndex (i arg width : Nat) : Nat := segBase i width + (arg % 32) % width

def shflBfly (i arg width : Nat) : Nat :=
  let bval := arg % 32
  if Nat.xor i bval < segBase i width + width then Nat.xor i bval else i

def shflUp (i arg width : Nat) : Nat :=
  let bval := arg % 32
  if bval ≤ i - segBase i width then i - bval else i

def shflDown (i arg width : Nat) : Nat :=
  let bval := arg % 32
  if bval < segBase i width + width - i then i + bval else i

-- The ISA pseudocode. Operand c packs cval = c[4:0] and mask = c[12:8].
def isaMask (width : Nat) : Nat := 32 - width
def isaMaxLane (i cval width : Nat) : Nat :=
  (i &&& isaMask width) ||| (cval &&& (31 - isaMask width))
def isaMinLane (i width : Nat) : Nat := i &&& isaMask width

def isaIndex (i b width : Nat) : Nat :=
  let j := isaMinLane i width ||| ((b % 32) &&& (31 - isaMask width))
  if j ≤ isaMaxLane i 31 width then j else i
def isaBfly (i b width : Nat) : Nat :=
  let j := i ^^^ (b % 32)
  if j ≤ isaMaxLane i 31 width then j else i
def isaUp (i b width : Nat) : Int :=
  let j : Int := (i : Int) - ((b % 32 : Nat) : Int)
  if (isaMaxLane i 0 width : Int) ≤ j then j else (i : Int)
def isaDown (i b width : Nat) : Nat :=
  let j := i + b % 32
  if j ≤ isaMaxLane i 31 width then j else i

theorem shflPeriodic (i arg q width : Nat) :
    shflIndex i (arg + 32 * q) width = shflIndex i arg width ∧
    shflBfly i (arg + 32 * q) width = shflBfly i arg width ∧
    shflUp i (arg + 32 * q) width = shflUp i arg width ∧
    shflDown i (arg + 32 * q) width = shflDown i arg width := by simp [shflIndex, shflBfly, shflUp, shflDown]

theorem segBaseEq (i width : Nat) : segBase i width + i % width = i := by exact Nat.sub_add_cancel (Nat.mod_le i width)

theorem subWarpSegmentAll : ∀ width ∈ subWarps, ∀ i, i < 32 →
    0 < width ∧ segBase i width + width ≤ 32 := by
      intro width
      intro h
      intro i
      intro h1
      refine ⟨?_, ?_⟩
      · grind [PtxSim.Formal.Arith.subWarps]
      · grind [PtxSim.Formal.Arith.segBase, PtxSim.Formal.Arith.subWarps]

theorem laneSum (i b r w : Nat) (h : b + r = i) (hr : r < w) : b ≤ i ∧ i < b + w := by exact ⟨by omega, by omega⟩

theorem segBaseLane (i width : Nat) (hw : 0 < width) :
    segBase i width ≤ i ∧ i < segBase i width + width := by exact ⟨(laneSum i _ _ width (segBaseEq i width) (Nat.mod_lt i hw)).1, (laneSum i _ _ width (segBaseEq i width) (Nat.mod_lt i hw)).2⟩

theorem subWarpSegment (i width : Nat) (hi : i < 32) (hw : width ∈ subWarps) :
    0 < width ∧ segBase i width + width ≤ 32 := by apply subWarpSegmentAll <;> assumption

theorem indexArith (r b w : Nat) (hr : r < w) (h₂ : b + w ≤ 32) :
    b ≤ b + r ∧ b + r < b + w ∧ b + r < 32 := by exact ⟨by omega, by omega, by omega⟩

theorem upArith (i v b w : Nat) (h₁ : b ≤ i ∧ i < b + w) (h₂ : b + w ≤ 32) :
    b ≤ (if v ≤ i - b then i - v else i) ∧ (if v ≤ i - b then i - v else i) < b + w ∧ (if v ≤ i - b then i - v else i) < 32 := by
      refine ⟨?_, ?_⟩
      · grind
      · refine ⟨?_, ?_⟩
        · grind
        · grind

theorem downArith (i v b w : Nat) (h₁ : b ≤ i ∧ i < b + w) (h₂ : b + w ≤ 32) :
    b ≤ (if v < b + w - i then i + v else i) ∧ (if v < b + w - i then i + v else i) < b + w ∧ (if v < b + w - i then i + v else i) < 32 := by
      refine ⟨?_, ?_⟩
      · grind
      · refine ⟨?_, ?_⟩
        · grind
        · grind

theorem shflIndexOfLane (i arg width : Nat) (hw : 0 < width) (h₂ : segBase i width + width ≤ 32) :
    segBase i width ≤ shflIndex i arg width ∧
    shflIndex i arg width < segBase i width + width ∧ shflIndex i arg width < 32 := by exact ⟨(indexArith _ _ width (Nat.mod_lt _ hw) h₂).1, (indexArith _ _ width (Nat.mod_lt _ hw) h₂).2.1, (indexArith _ _ width (Nat.mod_lt _ hw) h₂).2.2⟩

theorem shflUpOfLane (i arg width : Nat) (h₁ : segBase i width ≤ i ∧ i < segBase i width + width)
    (h₂ : segBase i width + width ≤ 32) :
    segBase i width ≤ shflUp i arg width ∧
    shflUp i arg width < segBase i width + width ∧ shflUp i arg width < 32 := by apply upArith <;> assumption

theorem shflDownOfLane (i arg width : Nat) (h₁ : segBase i width ≤ i ∧ i < segBase i width + width)
    (h₂ : segBase i width + width ≤ 32) :
    segBase i width ≤ shflDown i arg width ∧
    shflDown i arg width < segBase i width + width ∧ shflDown i arg width < 32 := by apply downArith <;> assumption

theorem subWarpPos (width : Nat) (hw : width ∈ subWarps) : 0 < width := by · grind [PtxSim.Formal.Arith.subWarps]

theorem subWarpFits (i width : Nat) (hw : width ∈ subWarps) (hi : i < 32) : segBase i width + width ≤ 32 := by exact (subWarpSegment i width hi hw).2

theorem subWarpLane (i width : Nat) (hw : width ∈ subWarps) :
    segBase i width ≤ i ∧ i < segBase i width + width := by exact ⟨(segBaseLane i width (subWarpPos width hw)).1, (segBaseLane i width (subWarpPos width hw)).2⟩

theorem shflIndexInSegment (i arg width : Nat) (hi : i < 32) (hw : width ∈ subWarps) :
    segBase i width ≤ shflIndex i arg width ∧
    shflIndex i arg width < segBase i width + width ∧ shflIndex i arg width < 32 := by exact ⟨(shflIndexOfLane i arg width (subWarpPos width hw) (subWarpFits i width hw hi)).1, (shflIndexOfLane i arg width (subWarpPos width hw) (subWarpFits i width hw hi)).2.1, (shflIndexOfLane i arg width (subWarpPos width hw) (subWarpFits i width hw hi)).2.2⟩

theorem shflUpInSegment (i arg width : Nat) (hi : i < 32) (hw : width ∈ subWarps) :
    segBase i width ≤ shflUp i arg width ∧
    shflUp i arg width < segBase i width + width ∧ shflUp i arg width < 32 := by exact ⟨(shflUpOfLane i arg width ⟨(subWarpLane i width hw).1, (subWarpLane i width hw).2⟩ (subWarpFits i width hw hi)).1, (shflUpOfLane i arg width ⟨(subWarpLane i width hw).1, (subWarpLane i width hw).2⟩ (subWarpFits i width hw hi)).2.1, (shflUpOfLane i arg width ⟨(subWarpLane i width hw).1, (subWarpLane i width hw).2⟩ (subWarpFits i width hw hi)).2.2⟩

theorem shflDownInSegment (i arg width : Nat) (hi : i < 32) (hw : width ∈ subWarps) :
    segBase i width ≤ shflDown i arg width ∧
    shflDown i arg width < segBase i width + width ∧ shflDown i arg width < 32 := by exact ⟨(shflDownOfLane i arg width ⟨(subWarpLane i width hw).1, (subWarpLane i width hw).2⟩ (subWarpFits i width hw hi)).1, (shflDownOfLane i arg width ⟨(subWarpLane i width hw).1, (subWarpLane i width hw).2⟩ (subWarpFits i width hw hi)).2.1, (shflDownOfLane i arg width ⟨(subWarpLane i width hw).1, (subWarpLane i width hw).2⟩ (subWarpFits i width hw hi)).2.2⟩

-- Below the width, xor permutes the sub-warp.
theorem xorShift (i a n : Nat) : Nat.xor i a >>> n = Nat.xor (i >>> n) (a >>> n) := by exact Nat.shiftRight_xor_distrib

theorem shiftZero (a n : Nat) (h : a < 2 ^ n) : a >>> n = 0 := by exact Nat.shiftRight_eq_zero a n h

theorem xorHigh (i a n : Nat) (h : a < 2 ^ n) : Nat.xor i a >>> n = i >>> n := by
  rw [xorShift]
  have h_inst := shiftZero a n h
  simp only [h_inst]
  apply Nat.xor_zero

theorem xorDiv (i a n : Nat) (h : a < 2 ^ n) : Nat.xor i a / 2 ^ n = i / 2 ^ n := by
  have := @xorHigh
  have := @Nat.shiftRight_eq_div_pow
  grind (splits := 4) (ematch := 3)

theorem xorDivPow (i a w n : Nat) (e : w = 2 ^ n) (h : a < w) : Nat.xor i a / w = i / w := by
  subst e
  apply xorDiv <;> assumption

theorem subWarpLogCheck : decide (∀ width ∈ subWarps, width = 2 ^ Nat.log2 width) = true := by first | assumption | rfl | contradiction

theorem subWarpLog : ∀ width ∈ subWarps, width = 2 ^ Nat.log2 width := by simpa using subWarpLogCheck

theorem xorDivWidth (i arg width : Nat) (hw : width ∈ subWarps) (ha : arg < width) :
    Nat.xor i arg / width = i / width := by exact xorDivPow i arg width _ (subWarpLog width hw) ha

theorem segBaseMul (i width : Nat) : segBase i width = width * (i / width) := by
  (
    have h1 := segBaseEq i width
    have h2 := Nat.div_add_mod i width
    omega
  )

theorem blockRange (x w : Nat) (hw : 0 < w) : w * (x / w) ≤ x ∧ x < w * (x / w) + w := by exact ⟨(laneSum x _ _ w (Nat.div_add_mod x w) (Nat.mod_lt x hw)).1, (laneSum x _ _ w (Nat.div_add_mod x w) (Nat.mod_lt x hw)).2⟩

theorem rangeVia (x b w p q : Nat) (h₁ : b = w * q) (h₂ : p = q) (h₃ : w * p ≤ x ∧ x < w * p + w) :
    b ≤ x ∧ x < b + w := by
      refine ⟨?_, ?_⟩
      · subst h₁
        subst h₂
        obtain ⟨h₃a, h₃b⟩ := h₃
        first | assumption | rfl | contradiction
      · subst h₁
        subst h₂
        obtain ⟨h₃a, h₃b⟩ := h₃
        first | assumption | rfl | contradiction

theorem xorSegment (i arg width : Nat) (hw : width ∈ subWarps) (_hi : i < 32) (ha : arg < width) :
    segBase i width ≤ Nat.xor i arg ∧ Nat.xor i arg < segBase i width + width := by exact ⟨(rangeVia _ _ width _ _ (segBaseMul i width) (xorDivWidth i arg width hw ha) ⟨(blockRange _ width (by omega)).1, (blockRange _ width (by omega)).2⟩).1, (rangeVia _ _ width _ _ (segBaseMul i width) (xorDivWidth i arg width hw ha) ⟨(blockRange _ width (by omega)).1, (blockRange _ width (by omega)).2⟩).2⟩

theorem subWarpLe (width : Nat) (hw : width ∈ subWarps) : width ≤ 32 := by · grind [subWarps]

theorem bflyTaken (i arg width : Nat) (ha : arg < 32)
    (h : Nat.xor i arg < segBase i width + width) : shflBfly i arg width = Nat.xor i arg := by
      have := @Nat.mod_eq_of_lt
      fun_induction Nat.add (segBase i width) width <;> simp_all [shflBfly]

theorem argBelow32 (arg width : Nat) (hw : width ∈ subWarps) (ha : arg < width) : arg < 32 := by exact Nat.lt_of_lt_of_le ha (subWarpLe width hw)

theorem xorBelow (i arg width : Nat) (hw : width ∈ subWarps) (hi : i < 32) (ha : arg < width) :
    Nat.xor i arg < segBase i width + width := by exact (xorSegment i arg width hw hi ha).2

theorem shflBflyIsXor (i arg width : Nat) (hw : width ∈ subWarps) (hi : i < 32) (ha : arg < width) :
    shflBfly i arg width = Nat.xor i arg := by exact bflyTaken i arg width (argBelow32 arg width hw ha) (xorBelow i arg width hw hi ha)

theorem xorTwice (i arg : Nat) : Nat.xor (Nat.xor i arg) arg = i := by simp [Nat.xor_assoc]

theorem xorCancel (i arg : Nat) : Nat.xor i (Nat.xor i arg) = arg := by
  simp_all
  grind (splits := 4) (ematch := 3)

theorem xorMoves (i arg : Nat) (h : 0 < arg) : Nat.xor i arg ≠ i := by
  intro h1
  (
    have := @xorCancel
    (
      simp_all
      grind (splits := 4) (ematch := 3)
    )
  )

theorem xorLane (i arg width : Nat) (hw : width ∈ subWarps) (hi : i < 32) (ha : arg < width) : Nat.xor i arg < 32 := by
  (
    have h1 := xorBelow i arg width hw hi ha
    have h2 := subWarpFits i width hw hi
    omega
  )

theorem shflBflyTwice (i arg width : Nat) (hw : width ∈ subWarps) (hi : i < 32) (ha : arg < width) :
    shflBfly (shflBfly i arg width) arg width = i := by
      have := @shflBflyIsXor
      have := @xorTwice
      have := @xorLane
      grind (splits := 4) (ematch := 3)

theorem bflyLow (i arg width : Nat) (hw : width ∈ subWarps) (hi : i < 32) (ha : arg < width) :
    segBase i width ≤ shflBfly i arg width := by
      (
        have h1 := shflBflyIsXor i arg width hw hi ha
        have h2 := xorSegment i arg width hw hi ha
        omega
      )

theorem bflyHigh (i arg width : Nat) (hw : width ∈ subWarps) (hi : i < 32) (ha : arg < width) :
    shflBfly i arg width < segBase i width + width := by
      (
        have h1 := shflBflyIsXor i arg width hw hi ha
        have h2 := xorSegment i arg width hw hi ha
        omega
      )

theorem bflyLane (i arg width : Nat) (hw : width ∈ subWarps) (hi : i < 32) (ha : arg < width) : shflBfly i arg width < 32 := by
  (
    have h1 := shflBflyIsXor i arg width hw hi ha
    have h2 := xorLane i arg width hw hi ha
    omega
  )

theorem shflBflyInSegment : ∀ width ∈ subWarps, ∀ i arg : Fin 32, arg.val < width →
    segBase i.val width ≤ shflBfly i.val arg.val width ∧
    shflBfly i.val arg.val width < segBase i.val width + width ∧
    shflBfly i.val arg.val width < 32 := by
      (
        intro width a i arg a1
        exact ⟨bflyLow _ _ width a (by omega) a1, bflyHigh _ _ width a (by omega) a1, bflyLane _ _ width a (by omega) a1⟩
      )

theorem shflBflyInvolution : ∀ width ∈ subWarps, ∀ i arg : Fin 32, arg.val < width →
    shflBfly (shflBfly i.val arg.val width) arg.val width = i.val := by
      (
        intro width a i arg a1
        exact shflBflyTwice _ _ width a (by omega) a1
      )

theorem shflBflyNoFixedPoint : ∀ width ∈ subWarps, ∀ i arg : Fin 32,
    0 < arg.val → arg.val < width → shflBfly i.val arg.val width ≠ i.val := by
      intro width
      intro h
      intro i
      intro arg
      intro h1
      have := @shflBflyIsXor
      have := @xorMoves
      grind (splits := 4) (ematch := 3)

-- arg < width is needed: PTX itself lets lane 16 of width 16 read lane 0.
theorem shflBflyLeavesSegment : segBase 16 16 = 16 ∧ shflBfly 16 16 16 = 0 := by simp [segBase, shflBfly]

-- The packed ISA operands as arithmetic: minLane, maxLane and the masked offset.
theorem blockCheck : decide (∀ width ∈ subWarps, ∀ i ∈ List.range 32,
    isaMinLane i width = width * (i / width) ∧ segBase i width = width * (i / width) ∧
    i / width < 32 / width) = true := by first | assumption | rfl | contradiction

theorem blockAll : ∀ width ∈ subWarps, ∀ i, i < 32 →
    isaMinLane i width = width * (i / width) ∧ segBase i width = width * (i / width) ∧
    i / width < 32 / width := by simpa using blockCheck

theorem orPow (k r n : Nat) (h : r < 2 ^ n) : 2 ^ n * k ||| r = 2 ^ n * k + r := by exact (Nat.two_pow_add_eq_or_of_lt h k).symm

theorem orOfPow (k r w n : Nat) (e : w = 2 ^ n) (h : r < w) : w * k ||| r = w * k + r := by
  subst e
  apply orPow <;> assumption

theorem orVia (m b r w k : Nat) (h₁ : m = w * k) (h₂ : b = w * k) (h₃ : w * k ||| r = w * k + r) :
    m ||| r = b + r := by
      subst h₁
      subst h₂
      exact h₃

theorem minIsMul (i width : Nat) (hw : width ∈ subWarps) (hi : i < 32) : isaMinLane i width = width * (i / width) := by exact (blockAll width hw i hi).1

theorem isaOrNat (i r width : Nat) (hw : width ∈ subWarps) (hi : i < 32) (hr : r < width) :
    isaMinLane i width ||| r = segBase i width + r := by exact orVia (isaMinLane i width) (segBase i width) r width (i / width) (minIsMul i width hw hi) (segBaseMul i width) (orOfPow (i / width) r width width.log2 (subWarpLog width hw) hr)

theorem isaOr : ∀ width ∈ subWarps, ∀ i, i < 32 → ∀ r, r < width →
    isaMinLane i width ||| r = segBase i width + r := by
      (
        intro width a i a1 r a2
        exact isaOrNat i r width a a1 a2
      )

theorem isaOffsetCheck : decide (∀ width ∈ subWarps, ∀ b ∈ List.range 32,
    b &&& (31 - isaMask width) = b % width) = true := by first | assumption | rfl | contradiction

theorem isaOffset : ∀ width ∈ subWarps, ∀ b, b < 32 → b &&& (31 - isaMask width) = b % width := by simpa using isaOffsetCheck

theorem isaOffsetNat (b width : Nat) (hw : width ∈ subWarps) :
    (b % 32) &&& (31 - isaMask width) = b % 32 % width := by exact isaOffset width hw _ (by omega)

theorem isaIndexLane (i b width : Nat) (hw : width ∈ subWarps) (hi : i < 32) :
    isaMinLane i width ||| ((b % 32) &&& (31 - isaMask width)) = segBase i width + b % 32 % width := by
      rw [isaOffsetNat]
      · exact isaOr width hw i hi (b % 32 % width) (Nat.mod_lt (b % 32) (subWarpPos width hw))
      · first | assumption | rfl | contradiction

theorem isaMax31Check : decide (∀ width ∈ subWarps, ∀ i ∈ List.range 32,
    isaMaxLane i 31 width + 1 = segBase i width + width) = true := by first | assumption | rfl | contradiction

theorem isaMax31All : ∀ width ∈ subWarps, ∀ i, i < 32 →
    isaMaxLane i 31 width + 1 = segBase i width + width := by simpa using isaMax31Check

theorem isaMax31 (i width : Nat) (hw : width ∈ subWarps) (hi : i < 32) :
    isaMaxLane i 31 width + 1 = segBase i width + width := by exact isaMax31All width hw i hi

theorem isaMax0Check : decide (∀ width ∈ subWarps, ∀ i ∈ List.range 32,
    isaMaxLane i 0 width = segBase i width) = true := by first | assumption | rfl | contradiction

theorem isaMax0All : ∀ width ∈ subWarps, ∀ i, i < 32 →
    isaMaxLane i 0 width = segBase i width := by simpa using isaMax0Check

theorem isaMax0 (i width : Nat) (hw : width ∈ subWarps) (hi : i < 32) : isaMaxLane i 0 width = segBase i width := by exact isaMax0All width hw i hi

theorem isaBflyOfLanes (i b width : Nat) (h : isaMaxLane i 31 width + 1 = segBase i width + width) :
    shflBfly i b width = isaBfly i b width := by
      fun_induction Nat.add (segBase i width) width <;> simp_all [shflBfly, isaBfly, isaMaxLane, segBase]
      grind (splits := 4) (ematch := 3)

theorem isaDownOfLanes (i b width : Nat) (h : isaMaxLane i 31 width + 1 = segBase i width + width ∧ i < segBase i width + width) :
    shflDown i b width = isaDown i b width := by
      obtain ⟨ha, hb⟩ := h
      fun_induction Nat.add (PtxSim.Formal.Arith.segBase i width) width <;> simp_all [PtxSim.Formal.Arith.shflDown, PtxSim.Formal.Arith.isaDown, PtxSim.Formal.Arith.isaMaxLane, PtxSim.Formal.Arith.segBase]
      rename_i x b1 h
      grind (splits := 4) (ematch := 3)

theorem isaUpOfLanes (i b width : Nat) (h : isaMaxLane i 0 width = segBase i width ∧ segBase i width ≤ i) :
    (shflUp i b width : Int) = isaUp i b width := by
      simp only [shflUp, isaUp]
      grind (splits := 4) (ematch := 3)

theorem isaIndexTaken (i b width : Nat)
    (h : isaMinLane i width ||| ((b % 32) &&& (31 - isaMask width)) ≤ isaMaxLane i 31 width) :
    isaIndex i b width = isaMinLane i width ||| ((b % 32) &&& (31 - isaMask width)) := by exact if_pos h

theorem isaFits (j m b r w : Nat) (h₁ : j = b + r) (h₂ : m + 1 = b + w) (hr : r < w) : j ≤ m := by exact by omega

theorem isaIndexLe (i b width : Nat) (hw : width ∈ subWarps) (hi : i < 32) :
    isaMinLane i width ||| ((b % 32) &&& (31 - isaMask width)) ≤ isaMaxLane i 31 width := by exact PtxSim.Formal.Arith.isaFits (PtxSim.Formal.Arith.isaMinLane i width ||| b % 32 &&& 31 - PtxSim.Formal.Arith.isaMask width) (PtxSim.Formal.Arith.isaMaxLane i 31 width) (PtxSim.Formal.Arith.segBase i width) (b % 32 % width) width (PtxSim.Formal.Arith.isaIndexLane i b width hw hi) (PtxSim.Formal.Arith.isaMax31All width hw i hi) (Nat.mod_lt (b % 32) (PtxSim.Formal.Arith.subWarpPos width hw))

theorem isaIndexVal (i b width : Nat) (hw : width ∈ subWarps) (hi : i < 32) :
    isaIndex i b width = segBase i width + b % 32 % width := by
      rw [isaIndexTaken]
      · apply isaIndexLane <;> assumption
      · apply isaIndexLe <;> assumption

theorem isaIndexEq (i b width : Nat) (hw : width ∈ subWarps) (hi : i < 32) :
    shflIndex i b width = isaIndex i b width := by
      rw [isaIndexVal]
      · first | assumption | rfl | contradiction
      · first | assumption | rfl | contradiction
      · first | assumption | rfl | contradiction

theorem isaBflyEq (i b width : Nat) (hw : width ∈ subWarps) (hi : i < 32) :
    shflBfly i b width = isaBfly i b width := by exact isaBflyOfLanes i b width (isaMax31 i width hw hi)

theorem isaUpEq (i b width : Nat) (hw : width ∈ subWarps) (hi : i < 32) :
    (shflUp i b width : Int) = isaUp i b width := by exact isaUpOfLanes i b width ⟨isaMax0 i width hw hi, (subWarpLane i width hw).1⟩

theorem isaDownEq (i b width : Nat) (hw : width ∈ subWarps) (hi : i < 32) :
    shflDown i b width = isaDown i b width := by exact isaDownOfLanes i b width ⟨isaMax31 i width hw hi, (subWarpLane i width hw).2⟩

theorem shflMatchesIsa : ∀ width ∈ subWarps, ∀ i b : Fin 32,
    shflIndex i.val b.val width = isaIndex i.val b.val width ∧
    shflBfly i.val b.val width = isaBfly i.val b.val width ∧
    (shflUp i.val b.val width : Int) = isaUp i.val b.val width ∧
    shflDown i.val b.val width = isaDown i.val b.val width := by
      (
        intro width a i b
        exact ⟨isaIndexEq _ _ width a (by omega), isaBflyEq _ _ width a (by omega), isaUpEq _ _ width a (by omega), isaDownEq _ _ width a (by omega)⟩
      )

-- Part 2. Packed integers, dp4a and the S32 mma.

def unpackS8 (x : Fin 256) : Int := if x.val < 128 then x.val else (x.val : Int) - 256
def unpackU8 (x : Fin 256) : Int := x.val
def unpackS4 (x : Fin 16) : Int := if x.val < 8 then x.val else (x.val : Int) - 16
def unpackU4 (x : Fin 16) : Int := x.val

theorem rangeS8 (x : Fin 256) : -128 ≤ unpackS8 x ∧ unpackS8 x ≤ 127 := by
  refine ⟨?_, ?_⟩
  · grind [PtxSim.Formal.Arith.unpackS8]
  · grind [PtxSim.Formal.Arith.unpackS8]

theorem rangeU8 (x : Fin 256) : 0 ≤ unpackU8 x ∧ unpackU8 x ≤ 255 := by
  refine ⟨?_, ?_⟩
  · simp [unpackU8]
  · grind [unpackU8]

theorem rangeS4 (x : Fin 16) : -8 ≤ unpackS4 x ∧ unpackS4 x ≤ 7 := by
  refine ⟨?_, ?_⟩
  · grind [PtxSim.Formal.Arith.unpackS4]
  · grind [PtxSim.Formal.Arith.unpackS4]

theorem rangeU4 (x : Fin 16) : 0 ≤ unpackU4 x ∧ unpackU4 x ≤ 15 := by
  refine ⟨?_, ?_⟩
  · simp_all [unpackU4]
  · grind [unpackU4]

theorem unpackBounds (x : Fin 256) (y : Fin 16) :
    (-128 ≤ unpackS8 x ∧ unpackS8 x ≤ 127) ∧ (0 ≤ unpackU8 x ∧ unpackU8 x ≤ 255) ∧
    (-8 ≤ unpackS4 y ∧ unpackS4 y ≤ 7) ∧ (0 ≤ unpackU4 y ∧ unpackU4 y ≤ 15) := by exact ⟨⟨(rangeS8 x).1, (rangeS8 x).2⟩, ⟨(rangeU8 x).1, (rangeU8 x).2⟩, ⟨(rangeS4 y).1, (rangeS4 y).2⟩, (rangeU4 y).1, (rangeU4 y).2⟩

-- (v ^ sign) - sign on 32-bit words, as detail::unpack<true, Width> computes it.
theorem unpackXorCheck : decide ((∀ x : Fin 256,
    ((BitVec.ofNat 32 x.val ^^^ 128#32) - 128#32).toInt = unpackS8 x) ∧ ∀ x : Fin 16,
    ((BitVec.ofNat 32 x.val ^^^ 8#32) - 8#32).toInt = unpackS4 x) = true := by
      try simp only [*]
      decide +kernel

theorem unpackS8Xor : ∀ x : Fin 256,
    ((BitVec.ofNat 32 x.val ^^^ 128#32) - 128#32).toInt = unpackS8 x := by
      have := @unpackXorCheck
      grind (splits := 4) (ematch := 3)

theorem unpackS4Xor : ∀ x : Fin 16,
    ((BitVec.ofNat 32 x.val ^^^ 8#32) - 8#32).toInt = unpackS4 x := by
      have := @unpackXorCheck
      grind (splits := 4) (ematch := 3)

theorem mulAbsBound (a b : Int) (m n : Nat) (ha : a.natAbs ≤ m) (hb : b.natAbs ≤ n) :
    (a * b).natAbs ≤ m * n := by simp_all [Int.natAbs_mul, Nat.mul_le_mul]

theorem absS8 (x : Fin 256) : (unpackS8 x).natAbs ≤ 128 := by grind [unpackS8]

theorem absU8 (x : Fin 256) : (unpackU8 x).natAbs ≤ 255 := by grind [unpackU8]

theorem absS4 (x : Fin 16) : (unpackS4 x).natAbs ≤ 8 := by grind [PtxSim.Formal.Arith.unpackS4]

theorem absU4 (x : Fin 16) : (unpackU4 x).natAbs ≤ 15 := by grind [unpackU4]

theorem nonnegU8 (x : Fin 256) : 0 ≤ unpackU8 x := by
  (
    unfold unpackU8
    omega
  )

theorem nonnegU4 (x : Fin 16) : 0 ≤ unpackU4 x := by
  (
    unfold unpackU4
    omega
  )

theorem absRange (z : Int) (m : Nat) (h : z.natAbs ≤ m) : -(m : Int) ≤ z ∧ z ≤ m := by exact ⟨by omega, by omega⟩

theorem prodAbsS8S8 (x y : Fin 256) : (unpackS8 x * unpackS8 y).natAbs ≤ 128 * 128 := by exact mulAbsBound _ _ _ _ (absS8 x) (absS8 y)

theorem prodS8S8 (x y : Fin 256) :
    -16384 ≤ unpackS8 x * unpackS8 y ∧ unpackS8 x * unpackS8 y ≤ 16384 := by exact ⟨(absRange _ _ (prodAbsS8S8 x y)).1, (absRange _ _ (prodAbsS8S8 x y)).2⟩

theorem prodAbsS8U8 (x y : Fin 256) : (unpackS8 x * unpackU8 y).natAbs ≤ 128 * 255 := by exact mulAbsBound _ _ _ _ (absS8 x) (absU8 y)

theorem prodS8U8 (x y : Fin 256) :
    -32640 ≤ unpackS8 x * unpackU8 y ∧ unpackS8 x * unpackU8 y ≤ 32640 := by exact ⟨(absRange _ _ (prodAbsS8U8 x y)).1, (absRange _ _ (prodAbsS8U8 x y)).2⟩

theorem prodAbsU8S8 (x y : Fin 256) : (unpackU8 x * unpackS8 y).natAbs ≤ 255 * 128 := by exact mulAbsBound _ _ _ _ (absU8 x) (absS8 y)

theorem prodU8S8 (x y : Fin 256) :
    -32640 ≤ unpackU8 x * unpackS8 y ∧ unpackU8 x * unpackS8 y ≤ 32640 := by exact ⟨(absRange _ _ (prodAbsU8S8 x y)).1, (absRange _ _ (prodAbsU8S8 x y)).2⟩

theorem prodAbsU8U8 (x y : Fin 256) : (unpackU8 x * unpackU8 y).natAbs ≤ 255 * 255 := by exact mulAbsBound _ _ _ _ (absU8 x) (absU8 y)

theorem prodU8U8 (x y : Fin 256) :
    0 ≤ unpackU8 x * unpackU8 y ∧ unpackU8 x * unpackU8 y ≤ 65025 := by exact ⟨Int.mul_nonneg (nonnegU8 x) (nonnegU8 y), (absRange _ _ (prodAbsU8U8 x y)).2⟩

theorem prodAbsS4S4 (x y : Fin 16) : (unpackS4 x * unpackS4 y).natAbs ≤ 8 * 8 := by exact mulAbsBound _ _ _ _ (absS4 x) (absS4 y)

theorem prodS4S4 (x y : Fin 16) :
    -64 ≤ unpackS4 x * unpackS4 y ∧ unpackS4 x * unpackS4 y ≤ 64 := by exact ⟨(absRange _ _ (prodAbsS4S4 x y)).1, (absRange _ _ (prodAbsS4S4 x y)).2⟩

theorem prodAbsS4U4 (x y : Fin 16) : (unpackS4 x * unpackU4 y).natAbs ≤ 8 * 15 := by exact mulAbsBound _ _ _ _ (absS4 x) (absU4 y)

theorem prodS4U4 (x y : Fin 16) :
    -120 ≤ unpackS4 x * unpackU4 y ∧ unpackS4 x * unpackU4 y ≤ 120 := by exact ⟨(absRange _ _ (prodAbsS4U4 x y)).1, (absRange _ _ (prodAbsS4U4 x y)).2⟩

theorem prodAbsU4S4 (x y : Fin 16) : (unpackU4 x * unpackS4 y).natAbs ≤ 15 * 8 := by exact mulAbsBound _ _ _ _ (absU4 x) (absS4 y)

theorem prodU4S4 (x y : Fin 16) :
    -120 ≤ unpackU4 x * unpackS4 y ∧ unpackU4 x * unpackS4 y ≤ 120 := by exact ⟨(absRange _ _ (prodAbsU4S4 x y)).1, (absRange _ _ (prodAbsU4S4 x y)).2⟩

theorem prodAbsU4U4 (x y : Fin 16) : (unpackU4 x * unpackU4 y).natAbs ≤ 15 * 15 := by exact mulAbsBound _ _ _ _ (absU4 x) (absU4 y)

theorem prodU4U4 (x y : Fin 16) :
    0 ≤ unpackU4 x * unpackU4 y ∧ unpackU4 x * unpackU4 y ≤ 225 := by exact ⟨Int.mul_nonneg (nonnegU4 x) (nonnegU4 y), (absRange _ _ (prodAbsU4U4 x y)).2⟩

theorem products8 (x y : Fin 256) :
    (-16384 ≤ unpackS8 x * unpackS8 y ∧ unpackS8 x * unpackS8 y ≤ 16384) ∧
    (-32640 ≤ unpackS8 x * unpackU8 y ∧ unpackS8 x * unpackU8 y ≤ 32640) ∧
    (-32640 ≤ unpackU8 x * unpackS8 y ∧ unpackU8 x * unpackS8 y ≤ 32640) ∧
    (0 ≤ unpackU8 x * unpackU8 y ∧ unpackU8 x * unpackU8 y ≤ 65025) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · simp only [PtxSim.Formal.Arith.prodS8S8]
        · simp only [PtxSim.Formal.Arith.prodS8S8]
      · refine ⟨?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · simp only [PtxSim.Formal.Arith.prodS8U8]
          · simp only [PtxSim.Formal.Arith.prodS8U8]
        · refine ⟨?_, ?_⟩
          · refine ⟨?_, ?_⟩
            · simp only [PtxSim.Formal.Arith.prodU8S8]
            · simp only [PtxSim.Formal.Arith.prodU8S8]
          · refine ⟨?_, ?_⟩
            · simp only [PtxSim.Formal.Arith.prodU8U8]
            · simp only [PtxSim.Formal.Arith.prodU8U8]

theorem products4 (x y : Fin 16) :
    (-64 ≤ unpackS4 x * unpackS4 y ∧ unpackS4 x * unpackS4 y ≤ 64) ∧
    (-120 ≤ unpackS4 x * unpackU4 y ∧ unpackS4 x * unpackU4 y ≤ 120) ∧
    (-120 ≤ unpackU4 x * unpackS4 y ∧ unpackU4 x * unpackS4 y ≤ 120) ∧
    (0 ≤ unpackU4 x * unpackU4 y ∧ unpackU4 x * unpackU4 y ≤ 225) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · simp only [PtxSim.Formal.Arith.prodS4S4]
        · simp only [PtxSim.Formal.Arith.prodS4S4]
      · refine ⟨?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · simp only [PtxSim.Formal.Arith.prodS4U4]
          · simp only [PtxSim.Formal.Arith.prodS4U4]
        · refine ⟨?_, ?_⟩
          · refine ⟨?_, ?_⟩
            · simp only [PtxSim.Formal.Arith.prodU4S4]
            · simp only [PtxSim.Formal.Arith.prodU4S4]
          · refine ⟨?_, ?_⟩
            · simp only [PtxSim.Formal.Arith.prodU4U4]
            · simp only [PtxSim.Formal.Arith.prodU4U4]

-- The loop `for (k = 0; k < K; ++k) dot += lhs[k] * rhs[k]` after n steps.
def dotAcc (a b : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => dotAcc a b n + a n * b n

theorem dotAccBound (a b : Nat → Int) (lo hi : Int)
    (h : ∀ k, lo ≤ a k * b k ∧ a k * b k ≤ hi) (n : Nat) :
    n * lo ≤ dotAcc a b n ∧ dotAcc a b n ≤ n * hi := by
      refine ⟨?_, ?_⟩
      · fun_induction dotAcc a b n <;> simp_all
        grind (splits := 4) (ematch := 3)
      · fun_induction dotAcc a b n <;> simp_all
        grind (splits := 4) (ematch := 3)

theorem linearS8S8 (x y : Nat → Fin 256) (n : Nat) :
    (n : Int) * (-16384) ≤ dotAcc (fun k => unpackS8 (x k)) (fun k => unpackS8 (y k)) n ∧
    dotAcc (fun k => unpackS8 (x k)) (fun k => unpackS8 (y k)) n ≤ (n : Int) * 16384 := by exact ⟨(dotAccBound _ _ _ _ (fun k => ⟨(prodS8S8 _ _).1, (prodS8S8 _ _).2⟩) n).1, (dotAccBound _ _ _ _ (fun k => ⟨(prodS8S8 _ _).1, (prodS8S8 _ _).2⟩) n).2⟩

theorem linearS8U8 (x y : Nat → Fin 256) (n : Nat) :
    (n : Int) * (-32640) ≤ dotAcc (fun k => unpackS8 (x k)) (fun k => unpackU8 (y k)) n ∧
    dotAcc (fun k => unpackS8 (x k)) (fun k => unpackU8 (y k)) n ≤ (n : Int) * 32640 := by exact ⟨(dotAccBound _ _ _ _ (fun k => ⟨(prodS8U8 _ _).1, (prodS8U8 _ _).2⟩) n).1, (dotAccBound _ _ _ _ (fun k => ⟨(prodS8U8 _ _).1, (prodS8U8 _ _).2⟩) n).2⟩

theorem linearU8S8 (x y : Nat → Fin 256) (n : Nat) :
    (n : Int) * (-32640) ≤ dotAcc (fun k => unpackU8 (x k)) (fun k => unpackS8 (y k)) n ∧
    dotAcc (fun k => unpackU8 (x k)) (fun k => unpackS8 (y k)) n ≤ (n : Int) * 32640 := by exact ⟨(dotAccBound _ _ _ _ (fun k => ⟨(prodU8S8 _ _).1, (prodU8S8 _ _).2⟩) n).1, (dotAccBound _ _ _ _ (fun k => ⟨(prodU8S8 _ _).1, (prodU8S8 _ _).2⟩) n).2⟩

theorem linearU8U8 (x y : Nat → Fin 256) (n : Nat) :
    (n : Int) * 0 ≤ dotAcc (fun k => unpackU8 (x k)) (fun k => unpackU8 (y k)) n ∧
    dotAcc (fun k => unpackU8 (x k)) (fun k => unpackU8 (y k)) n ≤ (n : Int) * 65025 := by exact ⟨(dotAccBound _ _ _ _ (fun k => ⟨(prodU8U8 _ _).1, (prodU8U8 _ _).2⟩) n).1, (dotAccBound _ _ _ _ (fun k => ⟨(prodU8U8 _ _).1, (prodU8U8 _ _).2⟩) n).2⟩

theorem termsS4S4 (x y : Nat → Fin 16) :
    ∀ k, -64 ≤ (fun k => unpackS4 (x k)) k * (fun k => unpackS4 (y k)) k ∧
      (fun k => unpackS4 (x k)) k * (fun k => unpackS4 (y k)) k ≤ 64 := by simp [prodS4S4]

theorem linearS4S4 (x y : Nat → Fin 16) (n : Nat) :
    (n : Int) * (-64) ≤ dotAcc (fun k => unpackS4 (x k)) (fun k => unpackS4 (y k)) n ∧
    dotAcc (fun k => unpackS4 (x k)) (fun k => unpackS4 (y k)) n ≤ (n : Int) * 64 := by exact ⟨(dotAccBound _ _ _ _ (fun k => ⟨(termsS4S4 x y k).1, (termsS4S4 x y k).2⟩) n).1, (dotAccBound _ _ _ _ (fun k => ⟨(termsS4S4 x y k).1, (termsS4S4 x y k).2⟩) n).2⟩

theorem termsS4U4 (x y : Nat → Fin 16) :
    ∀ k, -120 ≤ (fun k => unpackS4 (x k)) k * (fun k => unpackU4 (y k)) k ∧
      (fun k => unpackS4 (x k)) k * (fun k => unpackU4 (y k)) k ≤ 120 := by
        (
          intro k
          exact ⟨(PtxSim.Formal.Arith.prodS4U4 _ _).1, (PtxSim.Formal.Arith.prodS4U4 _ _).2⟩
        )

theorem linearS4U4 (x y : Nat → Fin 16) (n : Nat) :
    (n : Int) * (-120) ≤ dotAcc (fun k => unpackS4 (x k)) (fun k => unpackU4 (y k)) n ∧
    dotAcc (fun k => unpackS4 (x k)) (fun k => unpackU4 (y k)) n ≤ (n : Int) * 120 := by exact ⟨(dotAccBound _ _ _ _ (fun k => ⟨(termsS4U4 x y k).1, (termsS4U4 x y k).2⟩) n).1, (dotAccBound _ _ _ _ (fun k => ⟨(termsS4U4 x y k).1, (termsS4U4 x y k).2⟩) n).2⟩

theorem termsU4S4 (x y : Nat → Fin 16) :
    ∀ k, -120 ≤ (fun k => unpackU4 (x k)) k * (fun k => unpackS4 (y k)) k ∧
      (fun k => unpackU4 (x k)) k * (fun k => unpackS4 (y k)) k ≤ 120 := by simp [prodU4S4]

theorem linearU4S4 (x y : Nat → Fin 16) (n : Nat) :
    (n : Int) * (-120) ≤ dotAcc (fun k => unpackU4 (x k)) (fun k => unpackS4 (y k)) n ∧
    dotAcc (fun k => unpackU4 (x k)) (fun k => unpackS4 (y k)) n ≤ (n : Int) * 120 := by exact ⟨(dotAccBound _ _ _ _ (fun k => ⟨(termsU4S4 x y k).1, (termsU4S4 x y k).2⟩) n).1, (dotAccBound _ _ _ _ (fun k => ⟨(termsU4S4 x y k).1, (termsU4S4 x y k).2⟩) n).2⟩

theorem linearU4U4 (x y : Nat → Fin 16) (n : Nat) :
    (n : Int) * 0 ≤ dotAcc (fun k => unpackU4 (x k)) (fun k => unpackU4 (y k)) n ∧
    dotAcc (fun k => unpackU4 (x k)) (fun k => unpackU4 (y k)) n ≤ (n : Int) * 225 := by exact ⟨(dotAccBound _ _ _ _ (fun k => ⟨(prodU4U4 _ _).1, (prodU4U4 _ _).2⟩) n).1, (dotAccBound _ _ _ _ (fun k => ⟨(prodU4U4 _ _).1, (prodU4U4 _ _).2⟩) n).2⟩

theorem scaleS8S8 (z : Int) (n : Nat) (hn : n ≤ 32) (h : (n : Int) * (-16384) ≤ z ∧ z ≤ (n : Int) * 16384) :
    -524288 ≤ z ∧ z ≤ 524288 := by exact ⟨by omega, by omega⟩

theorem scaleS8U8 (z : Int) (n : Nat) (hn : n ≤ 32) (h : (n : Int) * (-32640) ≤ z ∧ z ≤ (n : Int) * 32640) :
    -1044480 ≤ z ∧ z ≤ 1044480 := by exact ⟨by omega, by omega⟩

theorem scaleU8S8 (z : Int) (n : Nat) (hn : n ≤ 32) (h : (n : Int) * (-32640) ≤ z ∧ z ≤ (n : Int) * 32640) :
    -1044480 ≤ z ∧ z ≤ 1044480 := by exact ⟨by omega, by omega⟩

theorem scaleU8U8 (z : Int) (n : Nat) (hn : n ≤ 32) (h : (n : Int) * 0 ≤ z ∧ z ≤ (n : Int) * 65025) :
    0 ≤ z ∧ z ≤ 2080800 := by exact ⟨h.1, by omega⟩

theorem scaleS4S4 (z : Int) (n : Nat) (hn : n ≤ 64) (h : (n : Int) * (-64) ≤ z ∧ z ≤ (n : Int) * 64) :
    -4096 ≤ z ∧ z ≤ 4096 := by exact ⟨by omega, by omega⟩

theorem scaleS4U4 (z : Int) (n : Nat) (hn : n ≤ 64) (h : (n : Int) * (-120) ≤ z ∧ z ≤ (n : Int) * 120) :
    -7680 ≤ z ∧ z ≤ 7680 := by exact ⟨by omega, by omega⟩

theorem scaleU4S4 (z : Int) (n : Nat) (hn : n ≤ 64) (h : (n : Int) * (-120) ≤ z ∧ z ≤ (n : Int) * 120) :
    -7680 ≤ z ∧ z ≤ 7680 := by exact ⟨by omega, by omega⟩

theorem scaleU4U4 (z : Int) (n : Nat) (hn : n ≤ 64) (h : (n : Int) * 0 ≤ z ∧ z ≤ (n : Int) * 225) :
    0 ≤ z ∧ z ≤ 14400 := by exact ⟨h.1, by omega⟩

-- n ≤ K covers every partial sum, so no signed overflow happens on the way.
theorem dotS8S8 (x y : Nat → Fin 256) (n : Nat) (hn : n ≤ 32) :
    -524288 ≤ dotAcc (fun k => unpackS8 (x k)) (fun k => unpackS8 (y k)) n ∧
    dotAcc (fun k => unpackS8 (x k)) (fun k => unpackS8 (y k)) n ≤ 524288 := by exact ⟨(scaleS8S8 _ n hn ⟨(linearS8S8 x y n).1, (linearS8S8 x y n).2⟩).1, (scaleS8S8 _ n hn ⟨(linearS8S8 x y n).1, (linearS8S8 x y n).2⟩).2⟩

theorem dotU8U8 (x y : Nat → Fin 256) (n : Nat) (hn : n ≤ 32) :
    0 ≤ dotAcc (fun k => unpackU8 (x k)) (fun k => unpackU8 (y k)) n ∧
    dotAcc (fun k => unpackU8 (x k)) (fun k => unpackU8 (y k)) n ≤ 2080800 := by exact ⟨(scaleU8U8 _ n hn ⟨(linearU8U8 x y n).1, (linearU8U8 x y n).2⟩).1, (scaleU8U8 _ n hn ⟨(linearU8U8 x y n).1, (linearU8U8 x y n).2⟩).2⟩

theorem dotS8U8 (x y : Nat → Fin 256) (n : Nat) (hn : n ≤ 32) :
    -1044480 ≤ dotAcc (fun k => unpackS8 (x k)) (fun k => unpackU8 (y k)) n ∧
    dotAcc (fun k => unpackS8 (x k)) (fun k => unpackU8 (y k)) n ≤ 1044480 := by exact ⟨(scaleS8U8 _ n hn ⟨(linearS8U8 x y n).1, (linearS8U8 x y n).2⟩).1, (scaleS8U8 _ n hn ⟨(linearS8U8 x y n).1, (linearS8U8 x y n).2⟩).2⟩

theorem dotU8S8 (x y : Nat → Fin 256) (n : Nat) (hn : n ≤ 32) :
    -1044480 ≤ dotAcc (fun k => unpackU8 (x k)) (fun k => unpackS8 (y k)) n ∧
    dotAcc (fun k => unpackU8 (x k)) (fun k => unpackS8 (y k)) n ≤ 1044480 := by exact ⟨(scaleU8S8 _ n hn ⟨(linearU8S8 x y n).1, (linearU8S8 x y n).2⟩).1, (scaleU8S8 _ n hn ⟨(linearU8S8 x y n).1, (linearU8S8 x y n).2⟩).2⟩

theorem dotS4S4 (x y : Nat → Fin 16) (n : Nat) (hn : n ≤ 64) :
    -4096 ≤ dotAcc (fun k => unpackS4 (x k)) (fun k => unpackS4 (y k)) n ∧
    dotAcc (fun k => unpackS4 (x k)) (fun k => unpackS4 (y k)) n ≤ 4096 := by exact ⟨(scaleS4S4 _ n hn ⟨(linearS4S4 x y n).1, (linearS4S4 x y n).2⟩).1, (scaleS4S4 _ n hn ⟨(linearS4S4 x y n).1, (linearS4S4 x y n).2⟩).2⟩

theorem dotU4U4 (x y : Nat → Fin 16) (n : Nat) (hn : n ≤ 64) :
    0 ≤ dotAcc (fun k => unpackU4 (x k)) (fun k => unpackU4 (y k)) n ∧
    dotAcc (fun k => unpackU4 (x k)) (fun k => unpackU4 (y k)) n ≤ 14400 := by exact ⟨(scaleU4U4 _ n hn ⟨(linearU4U4 x y n).1, (linearU4U4 x y n).2⟩).1, (scaleU4U4 _ n hn ⟨(linearU4U4 x y n).1, (linearU4U4 x y n).2⟩).2⟩

theorem dotS4U4 (x y : Nat → Fin 16) (n : Nat) (hn : n ≤ 64) :
    -7680 ≤ dotAcc (fun k => unpackS4 (x k)) (fun k => unpackU4 (y k)) n ∧
    dotAcc (fun k => unpackS4 (x k)) (fun k => unpackU4 (y k)) n ≤ 7680 := by exact ⟨(scaleS4U4 _ n hn ⟨(linearS4U4 x y n).1, (linearS4U4 x y n).2⟩).1, (scaleS4U4 _ n hn ⟨(linearS4U4 x y n).1, (linearS4U4 x y n).2⟩).2⟩

theorem dotU4S4 (x y : Nat → Fin 16) (n : Nat) (hn : n ≤ 64) :
    -7680 ≤ dotAcc (fun k => unpackU4 (x k)) (fun k => unpackS4 (y k)) n ∧
    dotAcc (fun k => unpackU4 (x k)) (fun k => unpackS4 (y k)) n ≤ 7680 := by exact ⟨(scaleU4S4 _ n hn ⟨(linearU4S4 x y n).1, (linearU4S4 x y n).2⟩).1, (scaleU4S4 _ n hn ⟨(linearU4S4 x y n).1, (linearU4S4 x y n).2⟩).2⟩

def fitsInt32 (z : Int) : Prop := -2147483648 ≤ z ∧ z ≤ 2147483647

theorem fitsOf (z lo hi : Int) (h : lo ≤ z ∧ z ≤ hi) (hl : -2147483648 ≤ lo) (hh : hi ≤ 2147483647) :
    fitsInt32 z := by
      obtain ⟨ha, hb⟩ := h
      exact ⟨by omega, by omega⟩

theorem fitsS8S8 (x y : Nat → Fin 256) (n : Nat) (hn : n ≤ 32) :
    fitsInt32 (dotAcc (fun k => unpackS8 (x k)) (fun k => unpackS8 (y k)) n) := by exact fitsOf _ _ _ ⟨(dotS8S8 x y n hn).1, (dotS8S8 x y n hn).2⟩ (by omega) (by omega)

theorem fitsS8U8 (x y : Nat → Fin 256) (n : Nat) (hn : n ≤ 32) :
    fitsInt32 (dotAcc (fun k => unpackS8 (x k)) (fun k => unpackU8 (y k)) n) := by exact fitsOf _ _ _ ⟨(dotS8U8 x y n hn).1, (dotS8U8 x y n hn).2⟩ (by omega) (by omega)

theorem fitsU8S8 (x y : Nat → Fin 256) (n : Nat) (hn : n ≤ 32) :
    fitsInt32 (dotAcc (fun k => unpackU8 (x k)) (fun k => unpackS8 (y k)) n) := by exact fitsOf _ _ _ ⟨(dotU8S8 x y n hn).1, (dotU8S8 x y n hn).2⟩ (by omega) (by omega)

theorem fitsU8U8 (x y : Nat → Fin 256) (n : Nat) (hn : n ≤ 32) :
    fitsInt32 (dotAcc (fun k => unpackU8 (x k)) (fun k => unpackU8 (y k)) n) := by exact fitsOf _ _ _ ⟨(dotU8U8 x y n hn).1, (dotU8U8 x y n hn).2⟩ (absRange _ _ (by omega)).1 (by omega)

theorem fitsS4S4 (x y : Nat → Fin 16) (n : Nat) (hn : n ≤ 64) :
    fitsInt32 (dotAcc (fun k => unpackS4 (x k)) (fun k => unpackS4 (y k)) n) := by exact fitsOf _ _ _ ⟨(dotS4S4 x y n hn).1, (dotS4S4 x y n hn).2⟩ (by omega) (by omega)

theorem fitsS4U4 (x y : Nat → Fin 16) (n : Nat) (hn : n ≤ 64) :
    fitsInt32 (dotAcc (fun k => unpackS4 (x k)) (fun k => unpackU4 (y k)) n) := by exact fitsOf _ _ _ ⟨(dotS4U4 x y n hn).1, (dotS4U4 x y n hn).2⟩ (by omega) (by omega)

theorem fitsU4S4 (x y : Nat → Fin 16) (n : Nat) (hn : n ≤ 64) :
    fitsInt32 (dotAcc (fun k => unpackU4 (x k)) (fun k => unpackS4 (y k)) n) := by exact fitsOf _ _ _ ⟨(dotU4S4 x y n hn).1, (dotU4S4 x y n hn).2⟩ (by omega) (by omega)

theorem fitsU4U4 (x y : Nat → Fin 16) (n : Nat) (hn : n ≤ 64) :
    fitsInt32 (dotAcc (fun k => unpackU4 (x k)) (fun k => unpackU4 (y k)) n) := by exact fitsOf _ _ _ ⟨(dotU4U4 x y n hn).1, (dotU4U4 x y n hn).2⟩ (absRange _ _ (by omega)).1 (by omega)

theorem mmaDotFitsInt32 (x y : Nat → Fin 256) (u v : Nat → Fin 16) (m n : Nat)
    (hm : m ≤ 32) (hn : n ≤ 64) :
    fitsInt32 (dotAcc (fun k => unpackS8 (x k)) (fun k => unpackS8 (y k)) m) ∧
    fitsInt32 (dotAcc (fun k => unpackU8 (x k)) (fun k => unpackU8 (y k)) m) ∧
    fitsInt32 (dotAcc (fun k => unpackS8 (x k)) (fun k => unpackU8 (y k)) m) ∧
    fitsInt32 (dotAcc (fun k => unpackU8 (x k)) (fun k => unpackS8 (y k)) m) ∧
    fitsInt32 (dotAcc (fun k => unpackS4 (u k)) (fun k => unpackS4 (v k)) n) ∧
    fitsInt32 (dotAcc (fun k => unpackU4 (u k)) (fun k => unpackU4 (v k)) n) ∧
    fitsInt32 (dotAcc (fun k => unpackS4 (u k)) (fun k => unpackU4 (v k)) n) ∧
    fitsInt32 (dotAcc (fun k => unpackU4 (u k)) (fun k => unpackS4 (v k)) n) := by exact ⟨fitsS8S8 x y m hm, fitsU8U8 x y m hm, fitsS8U8 x y m hm, fitsU8S8 x y m hm, fitsS4S4 u v n hn, fitsU4U4 u v n hn, fitsS4U4 u v n hn, fitsU4S4 u v n hn⟩

-- Reinterpretation of a uint32_t sum as int32_t.
def wrap32 (z : Int) : Int := (z + 2147483648) % 4294967296 - 2147483648

-- dot4 adds four products to c modulo 2^32, one at a time.
theorem dp4aWrapsOnce (c p q r s : Int) :
    wrap32 (wrap32 (wrap32 (wrap32 (c + p) + q) + r) + s) = wrap32 (c + (p + q + r + s)) ∧
    (fitsInt32 (c + (p + q + r + s)) →
      wrap32 (c + (p + q + r + s)) = c + (p + q + r + s)) := by
        refine ⟨?_, ?_⟩
        · grind [PtxSim.Formal.Arith.wrap32]
        · intro h
          simp only [PtxSim.Formal.Arith.wrap32]
          grind [PtxSim.Formal.Arith.fitsInt32]

def satfinite32 (acc dot : Int) : Int := max (-2147483648) (min 2147483647 (acc + dot))

theorem satLow (acc dot : Int) : -2147483648 ≤ satfinite32 acc dot := by exact Int.le_max_left _ _

theorem satHigh (acc dot : Int) : satfinite32 acc dot ≤ 2147483647 := by
  (
    unfold PtxSim.Formal.Arith.satfinite32
    omega
  )

theorem satfiniteInRange (acc dot : Int) :
    -2147483648 ≤ satfinite32 acc dot ∧ satfinite32 acc dot ≤ 2147483647 := by exact ⟨satLow acc dot, satHigh acc dot⟩

theorem satfiniteExact (acc dot : Int) (h : fitsInt32 (acc + dot)) :
    satfinite32 acc dot = acc + dot ∧ satfinite32 acc dot = wrap32 (acc + dot) := by
      refine ⟨?_, ?_⟩
      · (
          simp only [satfinite32]
          grind [fitsInt32]
        )
      · simp [satfinite32, wrap32]
        grind [fitsInt32]

theorem satfiniteMonotone (acc₁ dot₁ acc₂ dot₂ : Int) (h : acc₁ + dot₁ ≤ acc₂ + dot₂) :
    satfinite32 acc₁ dot₁ ≤ satfinite32 acc₂ dot₂ := by
      (
        unfold satfinite32
        omega
      )

theorem satfiniteZeroDot (acc dot : Int) :
    satfinite32 (satfinite32 acc dot) 0 = satfinite32 acc dot ∧
    (fitsInt32 acc → satfinite32 acc 0 = acc) := by
      refine ⟨?_, ?_⟩
      · (
          unfold satfinite32
          omega
        )
      · · (
            simp only [PtxSim.Formal.Arith.satfinite32]
            grind [fitsInt32]
          )

-- Part 3. detail::decode<E, M, Finite> as a binary32 word.
-- std::ldexp(float(mant), 1 - bias - M) is the subnormal branch with leading bit k.

def decodeBits (E M : Nat) (finite : Bool) (x : Nat) : Nat :=
  let maxExp := 2 ^ E - 1
  let bias := maxExp / 2
  let sign := (x >>> (E + M)) <<< 31
  let mant := x &&& (2 ^ M - 1)
  let exp := (x >>> M) &&& maxExp
  if exp = maxExp ∧ (finite = false ∨ mant = 2 ^ M - 1) then
    sign ||| 0x7f800000 ||| (mant <<< (23 - M))
  else if exp = 0 then
    if mant = 0 then sign
    else
      let k := Nat.log2 mant
      sign ||| ((127 - bias - M + 1 + k) <<< 23) ||| ((mant - 2 ^ k) <<< (23 - k))
  else sign ||| ((exp + 127 - bias) <<< 23) ||| (mant <<< (23 - M))

def decodeE4M3Bits (x : Nat) : Nat := decodeBits 4 3 true x
def decodeE5M2Bits (x : Nat) : Nat := decodeBits 5 2 false x
def decodeFp16Bits (x : Nat) : Nat := decodeBits 5 10 false x

def exp32 (w : Nat) : Nat := w / 2 ^ 23 % 256
def mant32 (w : Nat) : Nat := w % 2 ^ 23

-- Magnitude of a finite binary32 word in units of 2^-149.
def mag32 (w : Nat) : Nat :=
  if exp32 w = 0 then mant32 w else (2 ^ 23 + mant32 w) * 2 ^ (exp32 w - 1)
-- Magnitude of a finite source code in units of 2^(1 - bias - M).
def magSrc (E M x : Nat) : Nat :=
  if x / 2 ^ M % 2 ^ E = 0 then x % 2 ^ M
  else (2 ^ M + x % 2 ^ M) * 2 ^ (x / 2 ^ M % 2 ^ E - 1)

theorem e4m3NeverInfCheck : decide (∀ x : Fin 256,
    decodeE4M3Bits x.val ≠ 0x7f800000 ∧ decodeE4M3Bits x.val ≠ 0xff800000) = true := by
      try simp only [*]
      decide +kernel

theorem e4m3NeverInf : ∀ x : Fin 256,
    decodeE4M3Bits x.val ≠ 0x7f800000 ∧ decodeE4M3Bits x.val ≠ 0xff800000 := by simpa using e4m3NeverInfCheck

theorem e4m3NanIffCheck : decide (∀ x : Fin 256,
    exp32 (decodeE4M3Bits x.val) = 255 ↔ (x.val = 0x7f ∨ x.val = 0xff)) = true := by
      (
        try simp only [*]
        decide +kernel
      )

theorem e4m3NanIff : ∀ x : Fin 256,
    exp32 (decodeE4M3Bits x.val) = 255 ↔ (x.val = 0x7f ∨ x.val = 0xff) := by simpa using e4m3NanIffCheck

theorem e4m3Landmarks :
    decodeE4M3Bits 0x00 = 0x00000000 ∧ decodeE4M3Bits 0x80 = 0x80000000 ∧
    decodeE4M3Bits 0x01 = 0x3b000000 ∧ decodeE4M3Bits 0x7e = 0x43e00000 ∧
    decodeE4M3Bits 0xfe = 0xc3e00000 := by
      refine ⟨?_, ?_⟩
      · first | assumption | rfl | contradiction
      · refine ⟨?_, ?_⟩
        · first | assumption | rfl | contradiction
        · refine ⟨?_, ?_⟩
          · first | assumption | rfl | contradiction
          · refine ⟨?_, ?_⟩
            · first | assumption | rfl | contradiction
            · first | assumption | rfl | contradiction

-- The unit 2^-9 of e4m3 is 2^140 units of 2^-149.
theorem e4m3ExactValueCheck : decide (∀ x : Fin 256, x.val % 128 ≠ 0x7f →
    mag32 (decodeE4M3Bits x.val) = magSrc 4 3 x.val * 2 ^ 140 ∧
    decodeE4M3Bits x.val / 2 ^ 31 = x.val / 128) = true := by
      (
        try simp only [*]
        decide +kernel
      )

theorem e4m3ExactValue : ∀ x : Fin 256, x.val % 128 ≠ 0x7f →
    mag32 (decodeE4M3Bits x.val) = magSrc 4 3 x.val * 2 ^ 140 ∧
    decodeE4M3Bits x.val / 2 ^ 31 = x.val / 128 := by simpa using e4m3ExactValueCheck

theorem monoChain (f : Nat → Nat) (n a d : Nat) (h : ∀ k, k + 1 < n → f k < f (k + 1))
    (hb : a + d + 1 < n) : f a < f (a + d + 1) := by
      fun_induction Nat.add a d <;> simp_all
      grind (splits := 4) (ematch := 3)

theorem monoOfGap (f : Nat → Nat) (n a b d : Nat) (h : ∀ k, k + 1 < n → f k < f (k + 1))
    (e : b = a + d + 1) (hb : b < n) : f a < f b := by
      subst e
      apply monoChain <;> assumption

theorem gapEq (a b : Nat) (h : a < b) : b = a + (b - a - 1) + 1 := by exact by omega

theorem monoOfStep (f : Nat → Nat) (n a b : Nat) (h : ∀ k, k + 1 < n → f k < f (k + 1))
    (hab : a < b) (hb : b < n) : f a < f b := by exact monoOfGap f n a b _ h (gapEq a b hab) hb

theorem e4m3StepCheck : decide (∀ k ∈ List.range 126, decodeE4M3Bits k < decodeE4M3Bits (k + 1)) = true := by
  (
    try simp only [*]
    decide +kernel
  )

theorem e4m3StepAll : ∀ k, k < 126 → decodeE4M3Bits k < decodeE4M3Bits (k + 1) := by simpa using e4m3StepCheck

theorem e4m3Step (k : Nat) (h : k + 1 < 127) : decodeE4M3Bits k < decodeE4M3Bits (k + 1) := by exact e4m3StepAll k (by omega)

theorem e4m3StrictMono : ∀ a b : Fin 127, a.val < b.val →
    decodeE4M3Bits a.val < decodeE4M3Bits b.val := by
      (
        intro a b a1
        exact monoOfStep _ _ _ _ e4m3Step a1 (by omega)
      )

theorem eqOfMono (f : Nat → Nat) (a b : Nat) (h : f a = f b) (h₁ : a < b → f a < f b)
    (h₂ : b < a → f b < f a) : a = b := by exact by omega

theorem e4m3ValEq (a b : Fin 127) (h : decodeE4M3Bits a.val = decodeE4M3Bits b.val) : a.val = b.val := by exact eqOfMono _ _ _ h (e4m3StrictMono a b) (e4m3StrictMono b a)

theorem e4m3Injective (a b : Fin 127)
    (h : decodeE4M3Bits a.val = decodeE4M3Bits b.val) : a = b := by exact Fin.eq_of_val_eq (e4m3ValEq a b h)

theorem e5m2InfIffCheck : decide (∀ x : Fin 256,
    (decodeE5M2Bits x.val = 0x7f800000 ↔ x.val = 0x7c) ∧
    (decodeE5M2Bits x.val = 0xff800000 ↔ x.val = 0xfc)) = true := by
      (
        try simp only [*]
        decide +kernel
      )

theorem e5m2InfIff : ∀ x : Fin 256,
    (decodeE5M2Bits x.val = 0x7f800000 ↔ x.val = 0x7c) ∧
    (decodeE5M2Bits x.val = 0xff800000 ↔ x.val = 0xfc) := by simpa using e5m2InfIffCheck

theorem e5m2NanIffCheck : decide (∀ x : Fin 256,
    (exp32 (decodeE5M2Bits x.val) = 255 ∧ mant32 (decodeE5M2Bits x.val) ≠ 0) ↔
    x.val % 128 > 0x7c) = true := by
      (
        try simp only [*]
        decide +kernel
      )

theorem e5m2NanIff : ∀ x : Fin 256,
    (exp32 (decodeE5M2Bits x.val) = 255 ∧ mant32 (decodeE5M2Bits x.val) ≠ 0) ↔
    x.val % 128 > 0x7c := by simpa using e5m2NanIffCheck

-- The unit 2^-16 of e5m2 is 2^133 units of 2^-149.
theorem e5m2ExactValueCheck : decide (∀ x : Fin 256, x.val % 128 < 0x7c →
    mag32 (decodeE5M2Bits x.val) = magSrc 5 2 x.val * 2 ^ 133 ∧
    decodeE5M2Bits x.val / 2 ^ 31 = x.val / 128) = true := by
      (
        try simp only [*]
        decide +kernel
      )

theorem e5m2ExactValue : ∀ x : Fin 256, x.val % 128 < 0x7c →
    mag32 (decodeE5M2Bits x.val) = magSrc 5 2 x.val * 2 ^ 133 ∧
    decodeE5M2Bits x.val / 2 ^ 31 = x.val / 128 := by simpa using e5m2ExactValueCheck

theorem e5m2StepCheck : decide (∀ k ∈ List.range 124, decodeE5M2Bits k < decodeE5M2Bits (k + 1)) = true := by
  (
    try simp only [*]
    decide +kernel
  )

theorem e5m2StepAll : ∀ k, k < 124 → decodeE5M2Bits k < decodeE5M2Bits (k + 1) := by simpa using e5m2StepCheck

theorem e5m2Step (k : Nat) (h : k + 1 < 125) : decodeE5M2Bits k < decodeE5M2Bits (k + 1) := by exact e5m2StepAll k (by omega)

theorem e5m2StrictMono : ∀ a b : Fin 125, a.val < b.val →
    decodeE5M2Bits a.val < decodeE5M2Bits b.val := by
      (
        intro a b a1
        exact monoOfStep _ _ _ _ e5m2Step a1 (by omega)
      )

def bf16Bits (x : Fin 65536) : Nat := x.val <<< 16

theorem expOfMul (v : Nat) : v * 65536 / 2 ^ 23 % 256 = v / 2 ^ 7 % 256 := by omega

theorem mantOfMul (v : Nat) : v * 65536 % 2 ^ 23 = (v % 2 ^ 7) * 2 ^ 16 := by omega

theorem shl16 (v : Nat) : v <<< 16 = v * 65536 := by exact by omega

theorem signOfMul (v : Nat) : v * 65536 / 2 ^ 31 = v / 2 ^ 15 := by omega

theorem shlFields (w v : Nat) (h : w = v * 65536) :
    w / 2 ^ 31 = v / 2 ^ 15 ∧ w / 2 ^ 23 % 256 = v / 2 ^ 7 % 256 ∧ w % 2 ^ 23 = (v % 2 ^ 7) * 2 ^ 16 := by
      refine ⟨?_, ?_⟩
      · subst h
        apply signOfMul
      · refine ⟨?_, ?_⟩
        · subst h
          apply expOfMul
        · subst h
          apply mantOfMul

theorem bf16Fields (x : Fin 65536) :
    bf16Bits x / 2 ^ 31 = x.val / 2 ^ 15 ∧
    exp32 (bf16Bits x) = x.val / 2 ^ 7 % 256 ∧
    mant32 (bf16Bits x) = (x.val % 2 ^ 7) * 2 ^ 16 := by exact ⟨(shlFields _ _ (shl16 _)).1, (shlFields _ _ (shl16 _)).2.1, (shlFields _ _ (shl16 _)).2.2⟩

theorem shl16Inj (a b : Nat) (h : a <<< 16 = b <<< 16) : a = b := by exact by omega

theorem bf16Injective (a b : Fin 65536) (h : bf16Bits a = bf16Bits b) : a = b := by exact Fin.eq_of_val_eq (shl16Inj _ _ h)

def fp16NormalBits (sign exp mant : Nat) : Nat :=
  (sign <<< 31) ||| ((exp + 112) <<< 23) ||| (mant <<< 13)

theorem orCongr (a b c : Nat) (h : a = b) : a ||| c = b ||| c := by
  subst h
  exact Eq.refl (a ||| c)

theorem natVia (x y z : Nat) (h₁ : x = y) (h₂ : y = z) : x = z := by exact by omega

theorem joinShift (s e a b : Nat) : s <<< (a + b) ||| e <<< b = (s <<< a ||| e) <<< b := by simp only [Nat.shiftLeft_add, Nat.shiftLeft_or_distrib]

theorem shlCongr (x y b : Nat) (h : x = y) : x <<< b = y <<< b := by
  subst h
  exact Eq.refl (x <<< b)

theorem joinBase (s e a : Nat) (h : e < 2 ^ a) : s <<< a ||| e = s * 2 ^ a + e := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt]
  · simp only [Nat.shiftLeft_eq]
  · first | assumption | rfl | contradiction

theorem joinInner (s e a b : Nat) (h : e < 2 ^ a) : (s <<< a ||| e) <<< b = (s * 2 ^ a + e) <<< b := by exact shlCongr _ _ b (joinBase s e a h)

theorem joinVia (s e a b : Nat) (h₁ : s <<< (a + b) ||| e <<< b = (s <<< a ||| e) <<< b)
    (h₂ : (s <<< a ||| e) <<< b = (s * 2 ^ a + e) <<< b) :
    s <<< (a + b) ||| e <<< b = (s * 2 ^ a + e) <<< b := by exact natVia _ _ _ h₁ h₂

theorem joinFields (s e a b : Nat) (h : e < 2 ^ a) :
    s <<< (a + b) ||| e <<< b = (s * 2 ^ a + e) <<< b := by exact joinVia s e a b (joinShift s e a b) (joinInner s e a b h)

theorem joinAt (s e a b c : Nat) (hc : c = a + b) (h : e < 2 ^ a) :
    s <<< c ||| e <<< b = (s * 2 ^ a + e) <<< b := by
      subst hc
      apply joinFields <;> assumption

theorem joinHigh (s e : Nat) (h : e < 2 ^ 8) : s <<< 31 ||| e <<< 23 = (s * 2 ^ 8 + e) <<< 23 := by exact joinAt s e _ _ _ rfl h

theorem joinLow (a m : Nat) (h : m < 2 ^ 10) : a <<< 23 ||| m <<< 13 = (a * 2 ^ 10 + m) <<< 13 := by exact joinAt a m _ _ _ rfl h

theorem joinHighExp (s e : Nat) (h : e + 112 < 2 ^ 8) :
    s <<< 31 ||| (e + 112) <<< 23 = (s * 2 ^ 8 + (e + 112)) <<< 23 := by exact joinHigh s _ h

theorem fp16OrHigh (s e m : Nat) (h : e + 112 < 2 ^ 8) :
    (s <<< 31 ||| (e + 112) <<< 23) ||| m <<< 13 = (s * 2 ^ 8 + (e + 112)) <<< 23 ||| m <<< 13 := by exact orCongr _ _ _ (joinHighExp s e h)

theorem fp16Shifted (s e m : Nat) (h : e + 112 < 2 ^ 8) :
    fp16NormalBits s e m = (s * 2 ^ 8 + (e + 112)) <<< 23 ||| m <<< 13 := by exact fp16OrHigh s e m h

theorem fp16Joined (s e m : Nat) (h : e + 112 < 2 ^ 8) (hm : m < 2 ^ 10) :
    fp16NormalBits s e m = ((s * 2 ^ 8 + (e + 112)) * 2 ^ 10 + m) <<< 13 := by exact natVia _ _ _ (fp16Shifted s e m h) (joinLow _ m hm)

theorem shl13 (x : Nat) : x <<< 13 = x * 2 ^ 13 := by exact Nat.shiftLeft_eq x _

theorem fp16Scaled (s e m : Nat) (h : e + 112 < 2 ^ 8) (hm : m < 2 ^ 10) :
    fp16NormalBits s e m = ((s * 2 ^ 8 + (e + 112)) * 2 ^ 10 + m) * 2 ^ 13 := by exact natVia _ _ _ (fp16Joined s e m h hm) (shl13 _)

theorem sumVia (w s e m : Nat) (h : w = ((s * 2 ^ 8 + (e + 112)) * 2 ^ 10 + m) * 2 ^ 13) :
    w = s * 2 ^ 31 + (e + 112) * 2 ^ 23 + m * 2 ^ 13 := by
      subst h
      omega

theorem expSmall (e : Nat) (h : e ≤ 143) : e + 112 < 2 ^ 8 := by omega

theorem fp16SumOf (sign exp mant : Nat) (h : exp ≤ 143) (hm : mant < 1024) :
    fp16NormalBits sign exp mant = sign * 2 ^ 31 + (exp + 112) * 2 ^ 23 + mant * 2 ^ 13 := by
      apply sumVia
      apply fp16Scaled
      · apply expSmall <;> assumption
      · first | assumption | rfl | contradiction

-- The three fields do not overlap: the OR is a sum.
theorem fp16NormalIsSum (sign exp mant : Nat) (_hs : sign < 2)
    (_he : 1 ≤ exp ∧ exp ≤ 30) (hm : mant < 1024) :
    fp16NormalBits sign exp mant = sign * 2 ^ 31 + (exp + 112) * 2 ^ 23 + mant * 2 ^ 13 := by exact fp16SumOf sign exp mant (by omega) hm

theorem fieldArith (w s e m : Nat) (h : w = s * 2 ^ 31 + (e + 112) * 2 ^ 23 + m * 2 ^ 13)
    (he : 1 ≤ e ∧ e ≤ 30) (hm : m < 1024) :
    w / 2 ^ 31 = s ∧ w / 2 ^ 23 % 256 = e + 112 ∧ 113 ≤ w / 2 ^ 23 % 256 ∧ w / 2 ^ 23 % 256 ≤ 142 ∧
    w % 2 ^ 23 = m * 2 ^ 13 := by
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · subst h
          obtain ⟨hea, heb⟩ := he
          omega
        · refine ⟨?_, ?_⟩
          · subst h
            obtain ⟨hea, heb⟩ := he
            omega
          · refine ⟨?_, ?_⟩
            · subst h
              obtain ⟨hea, heb⟩ := he
              omega
            · subst h
              obtain ⟨hea, heb⟩ := he
              omega

theorem fieldArith32 (w s e m : Nat) (h : w = s * 2 ^ 31 + (e + 112) * 2 ^ 23 + m * 2 ^ 13)
    (he : 1 ≤ e ∧ e ≤ 30) (hm : m < 1024) :
    w / 2 ^ 31 = s ∧ exp32 w = e + 112 ∧ 113 ≤ exp32 w ∧ exp32 w ≤ 142 ∧ mant32 w = m * 2 ^ 13 := by apply fieldArith <;> assumption

theorem fp16NormalFields (sign exp mant : Nat) (hs : sign < 2)
    (he : 1 ≤ exp ∧ exp ≤ 30) (hm : mant < 1024) :
    fp16NormalBits sign exp mant / 2 ^ 31 = sign ∧
    exp32 (fp16NormalBits sign exp mant) = exp + 112 ∧
    113 ≤ exp32 (fp16NormalBits sign exp mant) ∧
    exp32 (fp16NormalBits sign exp mant) ≤ 142 ∧
    mant32 (fp16NormalBits sign exp mant) = mant * 2 ^ 13 := by exact ⟨(fieldArith32 _ sign exp mant (fp16NormalIsSum sign exp mant hs he hm) he hm).1, (fieldArith32 _ sign exp mant (fp16NormalIsSum sign exp mant hs he hm) he hm).2.1, (fieldArith32 _ sign exp mant (fp16NormalIsSum sign exp mant hs he hm) he hm).2.2.1, (fieldArith32 _ sign exp mant (fp16NormalIsSum sign exp mant hs he hm) he hm).2.2.2.1, (fieldArith32 _ sign exp mant (fp16NormalIsSum sign exp mant hs he hm) he hm).2.2.2.2⟩

theorem andLow10 (x : Nat) : x &&& (2 ^ 10 - 1) = x % 2 ^ 10 := by exact Nat.and_two_pow_sub_one_eq_mod x _

theorem andLow5 (x : Nat) : x &&& (2 ^ 5 - 1) = x % 2 ^ 5 := by exact Nat.and_two_pow_sub_one_eq_mod x _

theorem maskMant (x : Nat) : x &&& 1023 = x % 1024 := by exact andLow10 x

theorem maskExp (x : Nat) : x &&& 31 = x % 32 := by exact andLow5 x

theorem shiftSign (x : Nat) : x >>> 15 = x / 32768 := by exact by omega

theorem shiftExp (x : Nat) : x >>> 10 = x / 1024 := by exact by omega

theorem fp16DecodeShape (x : Nat) (h₀ : (x >>> 10) &&& 31 ≠ 0) (h₁ : (x >>> 10) &&& 31 ≠ 31) :
    decodeFp16Bits x = fp16NormalBits (x >>> 15) ((x >>> 10) &&& 31) (x &&& 1023) := by
      simp only [decodeFp16Bits, fp16NormalBits] at *
      simp_all [decodeBits]

theorem expField (x : Nat) : (x >>> 10) &&& 31 = x / 1024 % 32 := by simp only [maskExp, shiftExp]

theorem bitsCongr (s s' e e' m m' : Nat) (hs : s = s') (he : e = e') (hm : m = m') :
    fp16NormalBits s e m = fp16NormalBits s' e' m' := by
      subst hs
      subst he
      subst hm
      exact Eq.refl (fp16NormalBits s e m)

theorem expNe (x c : Nat) (h : x / 1024 % 32 ≠ c) : (x >>> 10) &&& 31 ≠ c := by simp_all [shiftExp, maskExp]

theorem bitsAt (x : Nat) : fp16NormalBits (x >>> 15) ((x >>> 10) &&& 31) (x &&& 1023) =
    fp16NormalBits (x / 32768) (x / 1024 % 32) (x % 1024) := by simp only [shiftSign, expField, maskMant]

theorem fp16DecodeMasked (x : Nat) (h₀ : x / 1024 % 32 ≠ 0) (h₁ : x / 1024 % 32 ≠ 31) :
    decodeFp16Bits x = fp16NormalBits (x >>> 15) ((x >>> 10) &&& 31) (x &&& 1023) := by
      apply fp16DecodeShape
      · have := @expNe
        grind (splits := 4) (ematch := 3)
      · apply expNe <;> assumption

theorem fp16DecodeOf (x : Nat) (h₀ : x / 1024 % 32 ≠ 0) (h₁ : x / 1024 % 32 ≠ 31) :
    decodeFp16Bits x = fp16NormalBits (x / 32768) (x / 1024 % 32) (x % 1024) := by exact natVia _ _ _ (fp16DecodeMasked x h₀ h₁) (bitsAt x)

theorem fp16DecodeNormal (x : Fin 65536)
    (he : 1 ≤ x.val / 1024 % 32 ∧ x.val / 1024 % 32 ≤ 30) :
    decodeFp16Bits x.val =
      fp16NormalBits (x.val / 32768) (x.val / 1024 % 32) (x.val % 1024) := by
        apply fp16DecodeOf
        · omega
        · omega

theorem monoArith (w₁ w₂ e₁ m₁ e₂ m₂ : Nat) (h₁ : w₁ = 0 * 2 ^ 31 + (e₁ + 112) * 2 ^ 23 + m₁ * 2 ^ 13)
    (h₂ : w₂ = 0 * 2 ^ 31 + (e₂ + 112) * 2 ^ 23 + m₂ * 2 ^ 13) (hm : m₁ < 1024)
    (h : e₁ < e₂ ∨ (e₁ = e₂ ∧ m₁ < m₂)) : w₁ < w₂ := by
      subst h₁
      subst h₂
      omega

theorem fp16NormalStrictMono (exp₁ mant₁ exp₂ mant₂ : Nat)
    (h₁ : 1 ≤ exp₁ ∧ exp₁ ≤ 30) (h₂ : 1 ≤ exp₂ ∧ exp₂ ≤ 30)
    (hm₁ : mant₁ < 1024) (hm₂ : mant₂ < 1024)
    (h : exp₁ < exp₂ ∨ (exp₁ = exp₂ ∧ mant₁ < mant₂)) :
    fp16NormalBits 0 exp₁ mant₁ < fp16NormalBits 0 exp₂ mant₂ := by exact monoArith _ _ exp₁ mant₁ exp₂ mant₂ (fp16SumOf _ exp₁ mant₁ (by omega) hm₁) (fp16SumOf _ exp₂ mant₂ (by omega) hm₂) hm₁ h

theorem decodeTop (sign mant exp : Nat) (h : exp = 31) (y : Nat) :
    (if exp = 31 ∧ (false = false ∨ mant = 1023) then sign ||| 0x7f800000 ||| mant <<< 13 else y) =
      sign ||| 0x7f800000 ||| mant <<< 13 := by grind

theorem specialRaw (x : Nat) (h : (x >>> 10) &&& 31 = 31) :
    decodeFp16Bits x = (x >>> 15) <<< 31 ||| 0x7f800000 ||| (x &&& 1023) <<< 13 := by exact decodeTop _ _ _ h _

theorem specialShape (x : Nat) (h : (x >>> 10) &&& 31 = 31) :
    decodeFp16Bits x = fp16NormalBits (x >>> 15) 143 (x &&& 1023) := by exact specialRaw x h

theorem specialSign (s m : Nat) (hm : m < 1024) : (s * 32768 + 31744 + m) >>> 15 = s := by exact by omega

theorem specialExp (s m : Nat) (hm : m < 1024) : ((s * 32768 + 31744 + m) >>> 10) &&& 31 = 31 := by exact natVia _ _ _ (expField _) (shl16Inj _ _ (by omega))

theorem specialMant (s m : Nat) (hm : m < 1024) : (s * 32768 + 31744 + m) &&& 1023 = m := by exact natVia _ _ m (maskMant _) (shl16Inj _ m (by omega))

theorem specialBits (s m : Nat) (hm : m < 1024) :
    fp16NormalBits ((s * 32768 + 31744 + m) >>> 15) 143 ((s * 32768 + 31744 + m) &&& 1023) = fp16NormalBits s 143 m := by exact bitsCongr _ s _ _ _ m (specialSign s m hm) rfl (specialMant s m hm)

theorem specialVia (s m : Nat) (h₁ : decodeFp16Bits (s * 32768 + 31744 + m) = fp16NormalBits ((s * 32768 + 31744 + m) >>> 15) 143 ((s * 32768 + 31744 + m) &&& 1023))
    (h₂ : fp16NormalBits ((s * 32768 + 31744 + m) >>> 15) 143 ((s * 32768 + 31744 + m) &&& 1023) = fp16NormalBits s 143 m) :
    decodeFp16Bits (s * 32768 + 31744 + m) = fp16NormalBits s 143 m := by exact by omega

theorem specialFields (s m : Nat) (hm : m < 1024) :
    decodeFp16Bits (s * 32768 + 31744 + m) = fp16NormalBits ((s * 32768 + 31744 + m) >>> 15) 143 ((s * 32768 + 31744 + m) &&& 1023) := by exact specialShape _ (specialExp s m hm)

theorem specialWord (s m : Nat) (hm : m < 1024) : decodeFp16Bits (s * 32768 + 31744 + m) = fp16NormalBits s 143 m := by exact specialVia s m (specialFields s m hm) (specialBits s m hm)

theorem specialSum (s m : Nat) (hm : m < 1024) :
    fp16NormalBits s 143 m = s * 2 ^ 31 + (143 + 112) * 2 ^ 23 + m * 2 ^ 13 := by exact fp16SumOf s _ m (by omega) hm

theorem fp16Special (s m : Nat) (hm : m < 1024) :
    decodeFp16Bits (s * 32768 + 31744 + m) = s * 2 ^ 31 + 0x7f800000 + m * 2 ^ 13 := by
      rw [specialWord]
      · apply specialSum <;> assumption
      · first | assumption | rfl | contradiction

theorem subRaw (x m s : Nat) (h : (x >>> 10) &&& 31 = 0) (hm : x &&& 1023 = m) (hs : (x >>> 15) <<< 31 = s) :
    decodeFp16Bits x = (if m = 0 then s else
      s ||| ((127 - 15 - 10 + 1 + Nat.log2 m) <<< 23) ||| ((m - 2 ^ Nat.log2 m) <<< (23 - Nat.log2 m))) := by
        (
          simp only [decodeFp16Bits] at *
          simp_all [decodeBits]
        )

theorem subOr (s m : Nat) : (if m = 0 then s else
      s ||| ((127 - 15 - 10 + 1 + Nat.log2 m) <<< 23) ||| ((m - 2 ^ Nat.log2 m) <<< (23 - Nat.log2 m))) = s ||| (if m = 0 then 0 else
      0 ||| ((127 - 15 - 10 + 1 + Nat.log2 m) <<< 23) ||| ((m - 2 ^ Nat.log2 m) <<< (23 - Nat.log2 m))) := by grind

theorem lowExp (m : Nat) (hm : m < 1024) : (m >>> 10) &&& 31 = 0 := by exact natVia _ _ _ (expField m) (shl16Inj _ _ (by omega))

theorem lowMant (m : Nat) (hm : m < 1024) : m &&& 1023 = m := by
  rw [PtxSim.Formal.Arith.maskMant]
  omega

theorem lowSign (m : Nat) (hm : m < 1024) : (m >>> 15) <<< 31 = 0 := by exact by omega

theorem negExp (m : Nat) (hm : m < 1024) : ((32768 + m) >>> 10) &&& 31 = 0 := by exact natVia _ _ _ (expField _) (shl16Inj _ _ (by omega))

theorem negMant (m : Nat) (hm : m < 1024) : (32768 + m) &&& 1023 = m := by
  rw [PtxSim.Formal.Arith.maskMant]
  omega

theorem negSign (m : Nat) (hm : m < 1024) : ((32768 + m) >>> 15) <<< 31 = 2147483648 := by exact by omega

theorem orVia3 (x y s z : Nat) (h₁ : x = s ||| z) (h₂ : y = z) : x = s ||| y := by exact Eq.trans h₁ (congrArg (fun x => s ||| x) (Eq.symm h₂))

theorem negRaw (m : Nat) (hm : m < 1024) : decodeFp16Bits (32768 + m) =
    (if m = 0 then 2147483648 else
      2147483648 ||| ((127 - 15 - 10 + 1 + Nat.log2 m) <<< 23) ||| ((m - 2 ^ Nat.log2 m) <<< (23 - Nat.log2 m))) := by exact subRaw _ m _ (negExp m hm) (negMant m hm) (negSign m hm)

theorem negShape (m : Nat) (hm : m < 1024) : decodeFp16Bits (32768 + m) =
    2147483648 ||| (if m = 0 then 0 else
      0 ||| ((127 - 15 - 10 + 1 + Nat.log2 m) <<< 23) ||| ((m - 2 ^ Nat.log2 m) <<< (23 - Nat.log2 m))) := by exact Eq.trans (negRaw m hm) (subOr _ m)

theorem lowShape (m : Nat) (hm : m < 1024) : decodeFp16Bits m = (if m = 0 then 0 else
      0 ||| ((127 - 15 - 10 + 1 + Nat.log2 m) <<< 23) ||| ((m - 2 ^ Nat.log2 m) <<< (23 - Nat.log2 m))) := by exact subRaw m m _ (lowExp m hm) (lowMant m hm) (lowSign m hm)

theorem subNegOr (m : Nat) (hm : m < 1024) : decodeFp16Bits (32768 + m) = 2147483648 ||| decodeFp16Bits m := by exact orVia3 _ _ _ _ (negShape m hm) (lowShape m hm)

theorem powJoin (k : Nat) (hk : k < 10) : 2 ^ (23 - k) * 2 ^ (102 + k) = 2 ^ 125 := by
  rw [← Nat.pow_add]
  grind (splits := 4) (ematch := 3)

theorem powHalf (k : Nat) (hk : k < 10) : 2 ^ k * 2 ^ (23 - k) = 2 ^ 23 := by
  rw [← Nat.pow_add]
  grind (splits := 4) (ematch := 3)

theorem magArith (a q r d T U : Nat) (h₁ : a * q = T) (h₂ : q * r = U) : (T + d * q) * r = (a + d) * U := by grind (splits := 4) (ematch := 3)

theorem mantLt (d a q T : Nat) (h : a * q = T) (hd : d < a) (hq : 0 < q) : d * q < T := by
  subst h
  exact Nat.mul_lt_mul_of_pos_right ‹_› ‹_›

theorem wordOr (e r : Nat) (hr : r < 2 ^ 23) : e <<< 23 ||| r = e * 2 ^ 23 + r := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt]
  · simp only [Nat.shiftLeft_eq]
  · assumption

theorem exp32Of (e r : Nat) (hr : r < 2 ^ 23) (he : e < 256) : exp32 (e * 2 ^ 23 + r) = e := by
  (
    unfold PtxSim.Formal.Arith.exp32
    omega
  )

theorem mant32Of (e r : Nat) (hr : r < 2 ^ 23) : mant32 (e * 2 ^ 23 + r) = r := by induction r <;> simp_all [mant32]

theorem magOfFields (w e r : Nat) (h₁ : exp32 w = e) (h₂ : mant32 w = r) (h : e ≠ 0) : mag32 w = (2 ^ 23 + r) * 2 ^ (e - 1) := by grind [mag32, mant32, exp32]

theorem logLt (m : Nat) (hm : m < 1024) (h₀ : m ≠ 0) : Nat.log2 m < 10 := by exact (Nat.log2_lt h₀).2 hm

theorem logLow (m : Nat) (h₀ : m ≠ 0) : 2 ^ Nat.log2 m ≤ m := by exact Nat.log2_self_le h₀

theorem logRest (m : Nat) (_h₀ : m ≠ 0) : m - 2 ^ Nat.log2 m < 2 ^ Nat.log2 m := by
  have := @Nat.lt_log2_self
  grind (splits := 4) (ematch := 3)

theorem restFits (m : Nat) (hm : m < 1024) (h₀ : m ≠ 0) : (m - 2 ^ Nat.log2 m) * 2 ^ (23 - Nat.log2 m) < 2 ^ 23 := by exact mantLt (m - 2 ^ m.log2) (2 ^ m.log2) (2 ^ (23 - m.log2)) (2 ^ 23) (powHalf m.log2 (logLt m hm h₀)) (logRest m h₀) (Nat.two_pow_pos (23 - m.log2))

theorem shapeRaw (m L : Nat) (h₀ : m ≠ 0) : (if m = 0 then 0 else 0 ||| ((127 - 15 - 10 + 1 + L) <<< 23) ||| ((m - 2 ^ L) <<< (23 - L))) = (103 + L) <<< 23 ||| (m - 2 ^ L) <<< (23 - L) := by grind

theorem posShape (m : Nat) (hm : m < 1024) (h₀ : m ≠ 0) : decodeFp16Bits m = (103 + Nat.log2 m) <<< 23 ||| (m - 2 ^ Nat.log2 m) <<< (23 - Nat.log2 m) := by exact Eq.trans (lowShape m hm) (shapeRaw m _ h₀)

theorem mulVia (w a d q : Nat) (h : w = a ||| d <<< q) : w = a ||| d * 2 ^ q := by
  subst h
  simp [Nat.shiftLeft_eq]

theorem posMul (m : Nat) (hm : m < 1024) (h₀ : m ≠ 0) : decodeFp16Bits m = (103 + Nat.log2 m) <<< 23 ||| (m - 2 ^ Nat.log2 m) * 2 ^ (23 - Nat.log2 m) := by exact mulVia _ _ _ _ (posShape m hm h₀)

theorem wordVia (w e r : Nat) (h : w = e <<< 23 ||| r) (hr : r < 2 ^ 23) : w = e * 2 ^ 23 + r := by exact Eq.trans h (wordOr e r hr)

theorem posWord (m : Nat) (hm : m < 1024) (h₀ : m ≠ 0) : decodeFp16Bits m = (103 + Nat.log2 m) * 2 ^ 23 + (m - 2 ^ Nat.log2 m) * 2 ^ (23 - Nat.log2 m) := by exact wordVia _ _ _ (posMul m hm h₀) (restFits m hm h₀)

theorem magWord (e r : Nat) (hr : r < 2 ^ 23) (he : e < 256) (h : e ≠ 0) : mag32 (e * 2 ^ 23 + r) = (2 ^ 23 + r) * 2 ^ (e - 1) := by exact magOfFields _ e r (exp32Of e r hr he) (mant32Of e r hr) h

theorem expPred (k r : Nat) : (2 ^ 23 + r) * 2 ^ (103 + k - 1) = (2 ^ 23 + r) * 2 ^ (102 + k) := by grind (splits := 4) (ematch := 3)

theorem magStep (k r : Nat) (hk : k < 10) (hr : r < 2 ^ 23) : mag32 ((103 + k) * 2 ^ 23 + r) = (2 ^ 23 + r) * 2 ^ (103 + k - 1) := by
  apply magWord
  · assumption
  · omega
  · omega

theorem magLog (k d : Nat) (hk : k < 10) (hr : d * 2 ^ (23 - k) < 2 ^ 23) : mag32 ((103 + k) * 2 ^ 23 + d * 2 ^ (23 - k)) = (2 ^ 23 + d * 2 ^ (23 - k)) * 2 ^ (102 + k) := by exact Eq.trans (magStep k _ hk hr) (expPred k _)

theorem magLogArith (k d : Nat) (hk : k < 10) : (2 ^ 23 + d * 2 ^ (23 - k)) * 2 ^ (102 + k) = (2 ^ k + d) * 2 ^ 125 := by exact magArith _ _ _ d _ _ (powHalf k hk) (powJoin k hk)

theorem magLogSum (k d : Nat) (hk : k < 10) (hr : d * 2 ^ (23 - k) < 2 ^ 23) : mag32 ((103 + k) * 2 ^ 23 + d * 2 ^ (23 - k)) = (2 ^ k + d) * 2 ^ 125 := by exact Eq.trans (magLog k d hk hr) (magLogArith k d hk)

theorem posMagSum (m : Nat) (hm : m < 1024) (h₀ : m ≠ 0) : mag32 (decodeFp16Bits m) = (2 ^ Nat.log2 m + (m - 2 ^ Nat.log2 m)) * 2 ^ 125 := by
  rw [posWord]
  · exact magLogSum m.log2 (m - 2 ^ m.log2) (logLt m hm h₀) (restFits m hm h₀)
  · exact of_eq_true (eq_true hm)
  · intro h
    subst h
    exact h₀ (Eq.refl 0)

theorem sumBack (m a U : Nat) (h : a ≤ m) : (a + (m - a)) * U = m * U := by grind (splits := 4) (ematch := 3)

theorem backLog (m : Nat) (h₀ : m ≠ 0) : (2 ^ Nat.log2 m + (m - 2 ^ Nat.log2 m)) * 2 ^ 125 = m * 2 ^ 125 := by exact sumBack m (2 ^ m.log2) (2 ^ 125) (logLow m h₀)

theorem magBack (m : Nat) (h₀ : m ≠ 0) (h : mag32 (decodeFp16Bits m) = (2 ^ Nat.log2 m + (m - 2 ^ Nat.log2 m)) * 2 ^ 125) : mag32 (decodeFp16Bits m) = m * 2 ^ 125 := by
  have := @backLog
  grind (splits := 4) (ematch := 3)

theorem posMag (m : Nat) (hm : m < 1024) (h₀ : m ≠ 0) : mag32 (decodeFp16Bits m) = m * 2 ^ 125 := by exact magBack m h₀ (posMagSum m hm h₀)

theorem zeroMag : mag32 (decodeFp16Bits 0) = 0 * 2 ^ 125 := by rfl

theorem zeroLow : decodeFp16Bits 0 < 2 ^ 31 := by decide

theorem magAtZero (m : Nat) (h : m = 0) : mag32 (decodeFp16Bits m) = m * 2 ^ 125 := by
  subst h
  exact zeroMag

theorem lowAtZero (m : Nat) (h : m = 0) : decodeFp16Bits m < 2 ^ 31 := by
  subst h
  exact zeroLow

theorem casesZero (m : Nat) (P : Prop) (h : m = 0 → P) (k : m ≠ 0 → P) : P := by grind (splits := 4) (ematch := 3)

theorem magCases (m : Nat) (h : m = 0 → mag32 (decodeFp16Bits m) = m * 2 ^ 125) (k : m ≠ 0 → mag32 (decodeFp16Bits m) = m * 2 ^ 125) : mag32 (decodeFp16Bits m) = m * 2 ^ 125 := by apply casesZero <;> assumption

theorem lowCases (m : Nat) (h : m = 0 → decodeFp16Bits m < 2 ^ 31) (k : m ≠ 0 → decodeFp16Bits m < 2 ^ 31) : decodeFp16Bits m < 2 ^ 31 := by apply casesZero <;> assumption

theorem subMag (m : Nat) (hm : m < 1024) : mag32 (decodeFp16Bits m) = m * 2 ^ 125 := by exact magCases m (magAtZero m) (posMag m hm)

theorem lowArith (w k r : Nat) (h : w = (103 + k) * 2 ^ 23 + r) (hk : k < 10) (hr : r < 2 ^ 23) : w < 2 ^ 31 := by omega

theorem posLow (m : Nat) (hm : m < 1024) (h₀ : m ≠ 0) : decodeFp16Bits m < 2 ^ 31 := by exact lowArith _ _ _ (posWord m hm h₀) (logLt m hm h₀) (restFits m hm h₀)

theorem subLow (m : Nat) (hm : m < 1024) : decodeFp16Bits m < 2 ^ 31 := by exact lowCases m (lowAtZero m) (posLow m hm)

theorem topOrPow (w : Nat) (h : w < 2 ^ 31) : 2 ^ 31 * 1 + w = 2 ^ 31 * 1 ||| w := by exact Nat.two_pow_add_eq_or_of_lt h _

theorem topOrLit (w : Nat) (h : w < 2 ^ 31) : 2 ^ 31 + w = 2147483648 ||| w := by exact topOrPow w h

theorem subTop (m : Nat) (hm : m < 1024) : 2 ^ 31 + decodeFp16Bits m = 2147483648 ||| decodeFp16Bits m := by exact topOrLit _ (subLow m hm)

theorem meetVia (x y z : Nat) (h : x = y) (k : z = y) : x = z := by exact by omega

theorem subNeg (m : Nat) (hm : m < 1024) : decodeFp16Bits (32768 + m) = 2 ^ 31 + decodeFp16Bits m := by exact meetVia _ _ _ (subNegOr m hm) (subTop m hm)

theorem signSplit (f : Nat → Nat) (s m : Nat) (hs : s < 2) (h : f (32768 + m) = 2 ^ 31 + f m) :
    f (s * 32768 + m) = s * 2 ^ 31 + f m := by grind (splits := 4) (ematch := 3)

theorem signSplitFp16 (s m : Nat) (hs : s < 2) (h : decodeFp16Bits (32768 + m) = 2 ^ 31 + decodeFp16Bits m) :
    decodeFp16Bits (s * 32768 + m) = s * 2 ^ 31 + decodeFp16Bits m := by exact signSplit _ s m hs h

theorem subWord (s m : Nat) (hs : s < 2) (hm : m < 1024) : decodeFp16Bits (s * 32768 + m) = s * 2 ^ 31 + decodeFp16Bits m := by exact signSplitFp16 s m hs (subNeg m hm)

theorem mantSigned (s w : Nat) : mant32 (s * 2 ^ 31 + w) = mant32 w := by grind [mant32]

theorem expOfSigned (s w : Nat) : (s * 2 ^ 31 + w) / 2 ^ 23 % 256 = w / 2 ^ 23 % 256 := by omega

theorem expSigned (s w : Nat) : exp32 (s * 2 ^ 31 + w) = exp32 w := by exact expOfSigned s w

theorem magCongr (x y : Nat) (h₁ : exp32 x = exp32 y) (h₂ : mant32 x = mant32 y) : mag32 x = mag32 y := by grind [mag32]

theorem magSigned (s w : Nat) : mag32 (s * 2 ^ 31 + w) = mag32 w := by exact magCongr _ w (expSigned s w) (mantSigned s w)

theorem magOf (x s w r : Nat) (h : x = s * 2 ^ 31 + w) (hr : mag32 w = r) : mag32 x = r := by
  subst h
  subst hr
  apply magSigned

theorem signOfSum (x s w : Nat) (h : x = s * 2 ^ 31 + w) (hw : w < 2 ^ 31) : x / 2 ^ 31 = s := by omega

theorem fp16SubMag (s m : Nat) (hs : s < 2) (hm : m < 1024) : mag32 (decodeFp16Bits (s * 32768 + m)) = m * 2 ^ 125 := by exact magOf _ s _ _ (subWord s m hs hm) (subMag m hm)

theorem fp16SubSign (s m : Nat) (hs : s < 2) (hm : m < 1024) : decodeFp16Bits (s * 32768 + m) / 2 ^ 31 = s := by exact PtxSim.Formal.Arith.signOfSum (PtxSim.Formal.Arith.decodeFp16Bits (s * 32768 + m)) s (PtxSim.Formal.Arith.decodeFp16Bits m) (PtxSim.Formal.Arith.signSplitFp16 s m hs (PtxSim.Formal.Arith.subNeg m hm)) (PtxSim.Formal.Arith.subLow m hm)

-- Exponent 0 is exact in units of 2^-24, exponent 31 keeps Inf and the NaN payload.
theorem fp16SubnormalAndSpecial : ∀ (s : Fin 2) (m : Fin 1024),
    mag32 (decodeFp16Bits (s.val * 32768 + m.val)) = m.val * 2 ^ 125 ∧
    decodeFp16Bits (s.val * 32768 + m.val) / 2 ^ 31 = s.val ∧
    decodeFp16Bits (s.val * 32768 + 31744 + m.val) =
      s.val * 2 ^ 31 + 0x7f800000 + m.val * 2 ^ 13 := by
        (
          intro s m
          exact ⟨fp16SubMag _ _ (by omega) (by omega), fp16SubSign _ _ (by omega) (by omega), fp16Special _ _ (by omega)⟩
        )

-- Part 4a. lop3 and the funnel shifts.

def lop3Index (a b c : BitVec 32) (i : Nat) : Nat :=
  4 * (a.getLsbD i).toNat + 2 * (b.getLsbD i).toNat + (c.getLsbD i).toNat

-- d |= ((Imm8 >> index) & 1) << i for the first n bits.
def lop3Loop (imm : BitVec 8) (a b c : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | n + 1 => lop3Loop imm a b c n |||
      ((BitVec.ofBool (imm.getLsbD (lop3Index a b c n))).setWidth 32 <<< n)

def lop3 (imm : BitVec 8) (a b c : BitVec 32) : BitVec 32 := lop3Loop imm a b c 32

theorem lop3LoopBit (imm : BitVec 8) (a b c : BitVec 32) (n i : Nat) (hi : i < 32) :
    (lop3Loop imm a b c n).getLsbD i =
      (decide (i < n) && imm.getLsbD (lop3Index a b c i)) := by
        fun_induction lop3Loop imm a b c n <;> simp_all
        grind (splits := 4) (ematch := 3)

theorem lop3BitWide (imm : BitVec 8) (a b c : BitVec 32) (i : Nat) (hi : i < 32) :
    (lop3 imm a b c).getLsbD i =
      (decide (i < 32) && imm.getLsbD (lop3Index a b c i)) := by exact lop3LoopBit imm a b c _ i hi

theorem lop3Bit (imm : BitVec 8) (a b c : BitVec 32) (i : Nat) (hi : i < 32) :
    (lop3 imm a b c).getLsbD i = imm.getLsbD (lop3Index a b c i) := by
      have h_inst := BitVec.getLsbD_eq_getElem (x := 0) hi
      have h_inst1 := BitVec.getLsbD_eq_getElem (x := 1) hi
      have h_inst2 := BitVec.getLsbD_eq_getElem (x := 2) hi
      have h_inst3 := BitVec.getLsbD_eq_getElem (x := a) hi
      have h_inst4 := BitVec.getLsbD_eq_getElem (x := b) hi
      have h_inst5 := BitVec.getLsbD_eq_getElem (x := PtxSim.Formal.Arith.lop3 imm a b c) hi
      simp only [h_inst5]
      have := @PtxSim.Formal.Arith.lop3BitWide
      grind (splits := 4) (ematch := 3)

theorem tableMuxCheck : decide (∀ x y z : Bool,
    (0xca#8).getLsbD (4 * x.toNat + 2 * y.toNat + z.toNat) = ((x && y) || (!x && z))) = true := by first | assumption | rfl | contradiction

theorem tableMux : ∀ x y z : Bool,
    (0xca#8).getLsbD (4 * x.toNat + 2 * y.toNat + z.toNat) = ((x && y) || (!x && z)) := by simp

theorem indexMux (a b c : BitVec 32) (i : Nat) :
    (0xca#8).getLsbD (lop3Index a b c i) = ((a.getLsbD i && b.getLsbD i) || (!a.getLsbD i && c.getLsbD i)) := by exact tableMux _ _ _

theorem lop3MuxBit (a b c : BitVec 32) (i : Nat) (hi : i < 32) :
    (lop3 0xca#8 a b c).getLsbD i = ((a.getLsbD i && b.getLsbD i) || (!a.getLsbD i && c.getLsbD i)) := by
      rw [← indexMux]
      apply lop3Bit <;> assumption

theorem lop3MuxBitWord (a b c : BitVec 32) (i : Nat) (hi : i < 32) :
    (lop3 0xca#8 a b c).getLsbD i = ((a &&& b) ||| (~~~a &&& c)).getLsbD i := by
      rw [PtxSim.Formal.Arith.lop3MuxBit]
      · grind (splits := 4) (ematch := 3)
      · first | assumption | rfl | contradiction

theorem tableXorCheck : decide (∀ x y z : Bool,
    (0x96#8).getLsbD (4 * x.toNat + 2 * y.toNat + z.toNat) = ((x ^^ y) ^^ z)) = true := by exact tableMuxCheck

theorem tableXor : ∀ x y z : Bool,
    (0x96#8).getLsbD (4 * x.toNat + 2 * y.toNat + z.toNat) = ((x ^^ y) ^^ z) := by simp

theorem indexXor (a b c : BitVec 32) (i : Nat) :
    (0x96#8).getLsbD (lop3Index a b c i) = ((a.getLsbD i ^^ b.getLsbD i) ^^ c.getLsbD i) := by exact tableXor _ _ _

theorem lop3XorBit (a b c : BitVec 32) (i : Nat) (hi : i < 32) :
    (lop3 0x96#8 a b c).getLsbD i = ((a.getLsbD i ^^ b.getLsbD i) ^^ c.getLsbD i) := by
      rw [← indexXor]
      apply lop3Bit <;> assumption

theorem xorBits (a b c : BitVec 32) (i : Nat) :
    (a ^^^ b ^^^ c).getLsbD i = ((a.getLsbD i ^^ b.getLsbD i) ^^ c.getLsbD i) := by grind (splits := 4) (ematch := 3)

theorem eqVia (x y z : Bool) (h₁ : x = y) (h₂ : z = y) : x = z := by exact Eq.trans h₁ (Eq.symm h₂)

theorem lop3XorBitWord (a b c : BitVec 32) (i : Nat) (hi : i < 32) :
    (lop3 0x96#8 a b c).getLsbD i = (a ^^^ b ^^^ c).getLsbD i := by exact eqVia _ _ _ (lop3XorBit a b c i hi) (xorBits a b c i)

theorem tableACheck : decide (∀ x y z : Bool,
    (0xf0#8).getLsbD (4 * x.toNat + 2 * y.toNat + z.toNat) = x) = true := by exact tableXorCheck

theorem tableA : ∀ x y z : Bool,
    (0xf0#8).getLsbD (4 * x.toNat + 2 * y.toNat + z.toNat) = x := by simp

theorem indexA (a b c : BitVec 32) (i : Nat) :
    (0xf0#8).getLsbD (lop3Index a b c i) = a.getLsbD i := by exact tableA _ _ _

theorem lop3ABit (a b c : BitVec 32) (i : Nat) (hi : i < 32) :
    (lop3 0xf0#8 a b c).getLsbD i = a.getLsbD i := by
      rw [lop3Bit]
      · apply indexA
      · first | assumption | rfl | contradiction

theorem lop3SelectA (a b c : BitVec 32) : lop3 0xf0#8 a b c = a := by exact BitVec.eq_of_getLsbD_eq (lop3ABit a b c)

theorem tableBCheck : decide (∀ x y z : Bool,
    (0xcc#8).getLsbD (4 * x.toNat + 2 * y.toNat + z.toNat) = y) = true := by exact tableACheck

theorem tableB : ∀ x y z : Bool,
    (0xcc#8).getLsbD (4 * x.toNat + 2 * y.toNat + z.toNat) = y := by simp

theorem indexB (a b c : BitVec 32) (i : Nat) :
    (0xcc#8).getLsbD (lop3Index a b c i) = b.getLsbD i := by exact tableB _ _ _

theorem lop3BBit (a b c : BitVec 32) (i : Nat) (hi : i < 32) :
    (lop3 0xcc#8 a b c).getLsbD i = b.getLsbD i := by
      rw [lop3Bit]
      · apply indexB
      · first | assumption | rfl | contradiction

theorem lop3SelectB (a b c : BitVec 32) : lop3 0xcc#8 a b c = b := by exact BitVec.eq_of_getLsbD_eq (lop3BBit a b c)

theorem tableCCheck : decide (∀ x y z : Bool,
    (0xaa#8).getLsbD (4 * x.toNat + 2 * y.toNat + z.toNat) = z) = true := by exact tableBCheck

theorem tableC : ∀ x y z : Bool,
    (0xaa#8).getLsbD (4 * x.toNat + 2 * y.toNat + z.toNat) = z := by simp

theorem indexC (a b c : BitVec 32) (i : Nat) :
    (0xaa#8).getLsbD (lop3Index a b c i) = c.getLsbD i := by exact tableC _ _ _

theorem lop3CBit (a b c : BitVec 32) (i : Nat) (hi : i < 32) :
    (lop3 0xaa#8 a b c).getLsbD i = c.getLsbD i := by
      have := @lop3Bit
      have := @indexC
      grind (splits := 4) (ematch := 3)

theorem lop3SelectC (a b c : BitVec 32) : lop3 0xaa#8 a b c = c := by exact BitVec.eq_of_getLsbD_eq (lop3CBit a b c)

theorem lop3Mux (a b c : BitVec 32) :
    lop3 0xca#8 a b c = (a &&& b) ||| (~~~a &&& c) := by exact BitVec.eq_of_getLsbD_eq (lop3MuxBitWord a b c)

theorem lop3Xor3 (a b c : BitVec 32) : lop3 0x96#8 a b c = a ^^^ b ^^^ c := by exact BitVec.eq_of_getLsbD_eq (lop3XorBitWord a b c)

-- PTX: immLut = F(ta, tb, tc) with ta = 0xF0, tb = 0xCC, tc = 0xAA.
theorem lop3Selectors (a b c : BitVec 32) :
    lop3 0xf0#8 a b c = a ∧ lop3 0xcc#8 a b c = b ∧ lop3 0xaa#8 a b c = c := by exact ⟨lop3SelectA a b c, lop3SelectB a b c, lop3SelectC a b c⟩

theorem lop3HomAndBit (f g : BitVec 8) (a b c : BitVec 32) (i : Nat) (hi : i < 32) :
    (lop3 (f &&& g) a b c).getLsbD i = (lop3 f a b c &&& lop3 g a b c).getLsbD i := by
      have h_inst := BitVec.getLsbD_eq_getElem (x := PtxSim.Formal.Arith.lop3 (f &&& g) a b c) hi
      simp only [h_inst]
      have h_inst1 := BitVec.getLsbD_eq_getElem (x := PtxSim.Formal.Arith.lop3 g a b c) hi
      have h_inst2 := BitVec.getLsbD_eq_getElem (x := PtxSim.Formal.Arith.lop3 f a b c) hi
      have h_inst3 := BitVec.getLsbD_eq_getElem (x := 0) hi
      have h_inst4 := BitVec.getLsbD_eq_getElem (x := 1) hi
      have h_inst5 := BitVec.getLsbD_eq_getElem (x := 2) hi
      have := @PtxSim.Formal.Arith.lop3Bit
      grind (splits := 4) (ematch := 3)

theorem lop3HomAnd (f g : BitVec 8) (a b c : BitVec 32) :
    lop3 (f &&& g) a b c = lop3 f a b c &&& lop3 g a b c := by exact BitVec.eq_of_getLsbD_eq (lop3HomAndBit f g a b c)

theorem lop3HomOrBit (f g : BitVec 8) (a b c : BitVec 32) (i : Nat) (hi : i < 32) :
    (lop3 (f ||| g) a b c).getLsbD i = (lop3 f a b c ||| lop3 g a b c).getLsbD i := by
      have := @lop3Bit
      grind (splits := 4) (ematch := 3)

theorem lop3HomOr (f g : BitVec 8) (a b c : BitVec 32) :
    lop3 (f ||| g) a b c = lop3 f a b c ||| lop3 g a b c := by exact BitVec.eq_of_getLsbD_eq (lop3HomOrBit f g a b c)

theorem lop3HomXorBit (f g : BitVec 8) (a b c : BitVec 32) (i : Nat) (hi : i < 32) :
    (lop3 (f ^^^ g) a b c).getLsbD i = (lop3 f a b c ^^^ lop3 g a b c).getLsbD i := by
      have h_inst := BitVec.getLsbD_eq_getElem (x := PtxSim.Formal.Arith.lop3 (f ^^^ g) a b c) hi
      simp only [h_inst]
      have h_inst1 := BitVec.getLsbD_eq_getElem (x := PtxSim.Formal.Arith.lop3 g a b c) hi
      have h_inst2 := BitVec.getLsbD_eq_getElem (x := PtxSim.Formal.Arith.lop3 f a b c) hi
      have h_inst3 := BitVec.getLsbD_eq_getElem (x := 0) hi
      have h_inst4 := BitVec.getLsbD_eq_getElem (x := 1) hi
      have := @PtxSim.Formal.Arith.lop3Bit
      grind (splits := 4) (ematch := 3)

theorem lop3HomXor (f g : BitVec 8) (a b c : BitVec 32) :
    lop3 (f ^^^ g) a b c = lop3 f a b c ^^^ lop3 g a b c := by exact BitVec.eq_of_getLsbD_eq (lop3HomXorBit f g a b c)

theorem lop3Homomorphism (f g : BitVec 8) (a b c : BitVec 32) :
    lop3 (f &&& g) a b c = lop3 f a b c &&& lop3 g a b c ∧
    lop3 (f ||| g) a b c = lop3 f a b c ||| lop3 g a b c ∧
    lop3 (f ^^^ g) a b c = lop3 f a b c ^^^ lop3 g a b c := by exact ⟨lop3HomAnd f g a b c, lop3HomOr f g a b c, lop3HomXor f g a b c⟩

def concat64 (lo hi : BitVec 32) : BitVec 64 := (hi.setWidth 64 <<< 32) ||| lo.setWidth 64
def funnelshiftL (lo hi : BitVec 32) (s : Nat) : BitVec 32 :=
  ((concat64 lo hi <<< (s &&& 31)) >>> 32).setWidth 32
def funnelshiftR (lo hi : BitVec 32) (s : Nat) : BitVec 32 :=
  (concat64 lo hi >>> (s &&& 31)).setWidth 32

theorem ltVia (a s : Nat) (h : a = s % 32) : a < 32 := by exact by omega

theorem mask5 (x : Nat) : x &&& (2 ^ 5 - 1) = x % 2 ^ 5 := by exact Nat.and_two_pow_sub_one_eq_mod x _

theorem maskMod (s : Nat) : s &&& 31 = s % 32 := by exact mask5 s

theorem maskLt (s : Nat) : s &&& 31 < 32 := by exact ltVia _ s (maskMod s)

theorem shiftMask (s : Nat) : s &&& 31 = s % 32 ∧ s &&& 31 < 32 := by exact ⟨maskMod s, maskLt s⟩

theorem funnelshiftZero (lo hi : BitVec 32) :
    funnelshiftL lo hi 0 = hi ∧ funnelshiftR lo hi 0 = lo := by exact ⟨by simp only [funnelshiftL, concat64] at *; grind, by simp only [funnelshiftR, concat64] at *; grind⟩

theorem concat64Bit (lo hi : BitVec 32) (i : Nat) :
    (concat64 lo hi).getLsbD i = if i < 32 then lo.getLsbD i else hi.getLsbD (i - 32) := by grind [concat64]

theorem funnelLeftWord (lo hi : BitVec 32) (r : Nat) (hr : r < 32) :
    ((concat64 lo hi <<< r) >>> 32).setWidth 32 = (hi <<< r) ||| (lo >>> (32 - r)) := by
      simp only [concat64] at *
      refine BitVec.eq_of_getLsbD_eq fun i hi_1 => ?_
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth] at *
      grind

theorem funnelRightWord (lo hi : BitVec 32) (r : Nat) (hr : r < 32) :
    (concat64 lo hi >>> r).setWidth 32 = (lo >>> r) ||| (hi <<< (32 - r)) := by
      simp only [concat64] at *
      refine BitVec.eq_of_getLsbD_eq fun i hi_1 => ?_
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth] at *
      grind

theorem funnelshiftLSplit (lo hi : BitVec 32) (s : Nat) :
    funnelshiftL lo hi s = (hi <<< (s % 32)) ||| (lo >>> (32 - s % 32)) := by
      simp [PtxSim.Formal.Arith.funnelshiftL, PtxSim.Formal.Arith.shiftMask]
      apply PtxSim.Formal.Arith.funnelLeftWord
      omega

theorem funnelRightMasked (lo hi : BitVec 32) (s : Nat) :
    (concat64 lo hi >>> (s % 32)).setWidth 32 = (lo >>> (s % 32)) ||| (hi <<< (32 - s % 32)) := by exact funnelRightWord lo hi _ (by omega)

theorem maskEq (s : Nat) : s &&& 31 = s % 32 := by exact (shiftMask s).1

theorem funnelRightMask (lo hi : BitVec 32) (s : Nat) :
    funnelshiftR lo hi s = (concat64 lo hi >>> (s % 32)).setWidth 32 := by
      rw [← maskEq]
      first | assumption | rfl | contradiction

theorem funnelshiftRSplit (lo hi : BitVec 32) (s : Nat) :
    funnelshiftR lo hi s = (lo >>> (s % 32)) ||| (hi <<< (32 - s % 32)) := by simp only [funnelRightMask, funnelRightMasked]

theorem funnelLeftPeriodic (lo hi : BitVec 32) (s q : Nat) :
    funnelshiftL lo hi (s + 32 * q) = funnelshiftL lo hi s := by simp [funnelshiftLSplit]

theorem funnelRightPeriodic (lo hi : BitVec 32) (s q : Nat) :
    funnelshiftR lo hi (s + 32 * q) = funnelshiftR lo hi s := by simp [funnelshiftRSplit]

theorem funnelshiftPeriodic (lo hi : BitVec 32) (s q : Nat) :
    funnelshiftL lo hi (s + 32 * q) = funnelshiftL lo hi s ∧
    funnelshiftR lo hi (s + 32 * q) = funnelshiftR lo hi s := by exact ⟨funnelLeftPeriodic lo hi s q, funnelRightPeriodic lo hi s q⟩

-- Part 4b. detail::banks on one ldmatrix wavefront of eight rows of four words.

structure BankState where
  seen : List Nat
  maxWays : Nat
  conflicts : Nat

def waysIn (words : List Nat) (b : Nat) : Nat := (words.filter (fun x => x % 32 == b)).length

def bankStep (s : BankState) (word : Nat) : BankState :=
  if s.seen.contains word then s
  else
    let n := waysIn s.seen (word % 32) + 1
    ⟨word :: s.seen, max s.maxWays n, s.conflicts + if n > 1 then 1 else 0⟩

def wavefront (word : Nat → Nat → Nat) : List Nat :=
  (List.range 8).flatMap fun r => (List.range 4).map fun w => word r w
def banks (word : Nat → Nat → Nat) : BankState := (wavefront word).foldl bankStep ⟨[], 0, 0⟩
def wavefrontReplays (word : Nat → Nat → Nat) : Nat := (banks word).maxWays - 1
def totalBankConflicts (word : Nat → Nat → Nat) : Nat := (banks word).conflicts

-- Distinct words of the wavefront in bank b, without the loop.
def bankWays (word : Nat → Nat → Nat) (b : Fin 32) : Nat := waysIn (wavefront word).eraseDups b.val
def excessWays (word : Nat → Nat → Nat) : Nat :=
  ((List.finRange 32).map fun b => bankWays word b - 1).sum

def wordPlain (r w : Nat) : Nat := 8 * r + w
def word32 (h r w : Nat) : Nat := 8 * r + 4 * Nat.xor h (r / 4 % 2) + w
def word64 (c r w : Nat) : Nat := 16 * r + 4 * Nat.xor c (r / 2 % 4) + w

-- conflicts and maxWays of the loop, for any words.
theorem bankStepInvariant (s : BankState) (word b : Nat)
    (h : waysIn s.seen b ≤ s.maxWays) :
    waysIn (bankStep s word).seen b ≤ (bankStep s word).maxWays ∧
    s.maxWays ≤ (bankStep s word).maxWays := by
      refine ⟨?_, ?_⟩
      · grind [PtxSim.Formal.Arith.waysIn, PtxSim.Formal.Arith.bankStep]
      · grind [PtxSim.Formal.Arith.bankStep, PtxSim.Formal.Arith.waysIn]

def waysFit (s : BankState) : Prop := ∀ b, waysIn s.seen b ≤ s.maxWays

theorem stepFit (s : BankState) (w : Nat) (h : waysFit s) : waysFit (bankStep s w) := by
  (
    unfold waysFit
    exact fun b => (bankStepInvariant s w b (h b)).1
  )

theorem listInd (P : List Nat → Prop) (h₀ : P []) (h₁ : ∀ w l, P l → P (w :: l)) : ∀ l, P l := by exact List.rec ‹_› ‹_›

def foldKeeps (l : List Nat) : Prop := ∀ s : BankState, waysFit s → waysFit (l.foldl bankStep s)

theorem keepsNil : foldKeeps [] := by
  (
    unfold foldKeeps
    exact fun s a => a
  )

theorem keepsCons (w : Nat) (l : List Nat) (h : foldKeeps l) : foldKeeps (w :: l) := by
  (
    unfold foldKeeps
    exact fun s a => h _ (stepFit s w a)
  )

theorem keepsAll (l : List Nat) : foldKeeps l := by
  apply listInd
  · exact keepsNil
  · apply keepsCons

theorem foldFit (l : List Nat) : ∀ s : BankState, waysFit s → waysFit (l.foldl bankStep s) := by apply keepsAll

theorem noWays (b : Nat) : waysIn [] b ≤ 0 := by simp [waysIn]

theorem emptyFit : waysFit ⟨[], 0, 0⟩ := by
  (
    unfold waysFit
    exact noWays
  )

theorem banksFit (word : Nat → Nat → Nat) : waysFit (banks word) := by exact foldFit _ _ emptyFit

theorem seenWays (word : Nat → Nat → Nat) (b : Nat) : waysIn (banks word).seen b ≤ (banks word).maxWays := by apply banksFit

theorem waysOfSeen (word : Nat → Nat → Nat) (b : Fin 32)
    (h : (banks word).seen.reverse = (wavefront word).eraseDups) : bankWays word b = waysIn (banks word).seen b.val := by grind [bankWays, waysIn]

theorem leEq (a b c : Nat) (h : a ≤ b) (e : b = c) : a ≤ c := by exact by omega

theorem eqLe (a b c : Nat) (e : a = b) (h : b ≤ c) : a ≤ c := by exact by omega

theorem oneWaySeen (word : Nat → Nat → Nat) (b : Fin 32) (m : (banks word).maxWays = 1) :
    waysIn (banks word).seen b.val ≤ 1 := by exact leEq _ _ _ (seenWays word _) m

theorem oneWayVia (word : Nat → Nat → Nat) (b : Fin 32)
    (h : (banks word).seen.reverse = (wavefront word).eraseDups) (m : (banks word).maxWays = 1) :
    bankWays word b ≤ 1 := by exact eqLe _ _ _ (waysOfSeen word b h) (oneWaySeen word b m)

theorem bankCheck : decide (
    (∀ h : Fin 2, (banks (word32 h.val)).seen.reverse = (wavefront (word32 h.val)).eraseDups) ∧
    (∀ c : Fin 4, (banks (word64 c.val)).seen.reverse = (wavefront (word64 c.val)).eraseDups) ∧
    ((∀ b : Fin 32, bankWays wordPlain b = if b.val % 8 < 4 then 2 else 0) ∧
    excessWays wordPlain = 16) ∧
    (∀ h : Fin 2, (banks (word32 h.val)).maxWays = 1 ∧
    wavefrontReplays (word32 h.val) = 0 ∧ totalBankConflicts (word32 h.val) = 0) ∧
    (∀ c : Fin 4, (banks (word64 c.val)).maxWays = 1 ∧
    wavefrontReplays (word64 c.val) = 0 ∧ totalBankConflicts (word64 c.val) = 0) ∧
    ((banks wordPlain).maxWays = 2 ∧
    wavefrontReplays wordPlain = 1 ∧ totalBankConflicts wordPlain = 16)) = true := by
      try simp only [*]
      decide +kernel

theorem bankFacts0 :
    (∀ h : Fin 2, (banks (word32 h.val)).seen.reverse = (wavefront (word32 h.val)).eraseDups) ∧
    (∀ c : Fin 4, (banks (word64 c.val)).seen.reverse = (wavefront (word64 c.val)).eraseDups) ∧
    ((∀ b : Fin 32, bankWays wordPlain b = if b.val % 8 < 4 then 2 else 0) ∧
    excessWays wordPlain = 16) ∧
    (∀ h : Fin 2, (banks (word32 h.val)).maxWays = 1 ∧
    wavefrontReplays (word32 h.val) = 0 ∧ totalBankConflicts (word32 h.val) = 0) ∧
    (∀ c : Fin 4, (banks (word64 c.val)).maxWays = 1 ∧
    wavefrontReplays (word64 c.val) = 0 ∧ totalBankConflicts (word64 c.val) = 0) ∧
    ((banks wordPlain).maxWays = 2 ∧
    wavefrontReplays wordPlain = 1 ∧ totalBankConflicts wordPlain = 16) := by simpa using bankCheck

theorem bankFacts1 :
    (∀ c : Fin 4, (banks (word64 c.val)).seen.reverse = (wavefront (word64 c.val)).eraseDups) ∧
    ((∀ b : Fin 32, bankWays wordPlain b = if b.val % 8 < 4 then 2 else 0) ∧
    excessWays wordPlain = 16) ∧
    (∀ h : Fin 2, (banks (word32 h.val)).maxWays = 1 ∧
    wavefrontReplays (word32 h.val) = 0 ∧ totalBankConflicts (word32 h.val) = 0) ∧
    (∀ c : Fin 4, (banks (word64 c.val)).maxWays = 1 ∧
    wavefrontReplays (word64 c.val) = 0 ∧ totalBankConflicts (word64 c.val) = 0) ∧
    ((banks wordPlain).maxWays = 2 ∧
    wavefrontReplays wordPlain = 1 ∧ totalBankConflicts wordPlain = 16) := by simp [bankFacts0]

theorem bankFacts2 :
    ((∀ b : Fin 32, bankWays wordPlain b = if b.val % 8 < 4 then 2 else 0) ∧
    excessWays wordPlain = 16) ∧
    (∀ h : Fin 2, (banks (word32 h.val)).maxWays = 1 ∧
    wavefrontReplays (word32 h.val) = 0 ∧ totalBankConflicts (word32 h.val) = 0) ∧
    (∀ c : Fin 4, (banks (word64 c.val)).maxWays = 1 ∧
    wavefrontReplays (word64 c.val) = 0 ∧ totalBankConflicts (word64 c.val) = 0) ∧
    ((banks wordPlain).maxWays = 2 ∧
    wavefrontReplays wordPlain = 1 ∧ totalBankConflicts wordPlain = 16) := by simp [bankFacts1]

theorem bankFacts3 :
    (∀ h : Fin 2, (banks (word32 h.val)).maxWays = 1 ∧
    wavefrontReplays (word32 h.val) = 0 ∧ totalBankConflicts (word32 h.val) = 0) ∧
    (∀ c : Fin 4, (banks (word64 c.val)).maxWays = 1 ∧
    wavefrontReplays (word64 c.val) = 0 ∧ totalBankConflicts (word64 c.val) = 0) ∧
    ((banks wordPlain).maxWays = 2 ∧
    wavefrontReplays wordPlain = 1 ∧ totalBankConflicts wordPlain = 16) := by simp [bankFacts2]

theorem bankFacts4 :
    (∀ c : Fin 4, (banks (word64 c.val)).maxWays = 1 ∧
    wavefrontReplays (word64 c.val) = 0 ∧ totalBankConflicts (word64 c.val) = 0) ∧
    ((banks wordPlain).maxWays = 2 ∧
    wavefrontReplays wordPlain = 1 ∧ totalBankConflicts wordPlain = 16) := by simp [bankFacts3]

theorem max32 (h : Fin 2) : (banks (word32 h.val)).maxWays = 1 := by simp [bankFacts3]

theorem seen32 (h : Fin 2) : (banks (word32 h.val)).seen.reverse = (wavefront (word32 h.val)).eraseDups := by exact bankFacts0.1 h

theorem oneWay32 (h : Fin 2) (b : Fin 32) : bankWays (word32 h.val) b ≤ 1 := by exact oneWayVia _ b (seen32 h) (max32 h)

theorem max64 (c : Fin 4) : (banks (word64 c.val)).maxWays = 1 := by simp [bankFacts4]

theorem seen64 (c : Fin 4) : (banks (word64 c.val)).seen.reverse = (wavefront (word64 c.val)).eraseDups := by exact bankFacts1.1 c

theorem oneWay64 (c : Fin 4) (b : Fin 32) : bankWays (word64 c.val) b ≤ 1 := by exact oneWayVia _ b (seen64 c) (max64 c)

theorem swizzle32OneWay : ∀ (h : Fin 2) (b : Fin 32), bankWays (word32 h.val) b ≤ 1 := by exact oneWay32

theorem swizzle64OneWay : ∀ (c : Fin 4) (b : Fin 32), bankWays (word64 c.val) b ≤ 1 := by exact oneWay64

theorem swizzle32NoReplay : ∀ h : Fin 2, (banks (word32 h.val)).maxWays = 1 ∧
    wavefrontReplays (word32 h.val) = 0 ∧ totalBankConflicts (word32 h.val) = 0 := by simp [bankFacts3]

theorem swizzle64NoReplay : ∀ c : Fin 4, (banks (word64 c.val)).maxWays = 1 ∧
    wavefrontReplays (word64 c.val) = 0 ∧ totalBankConflicts (word64 c.val) = 0 := by simp [bankFacts4]

theorem plainTwoWays :
    (∀ b : Fin 32, bankWays wordPlain b = if b.val % 8 < 4 then 2 else 0) ∧
    excessWays wordPlain = 16 := by simp [bankFacts2]

theorem plainOneReplay : (banks wordPlain).maxWays = 2 ∧
    wavefrontReplays wordPlain = 1 ∧ totalBankConflicts wordPlain = 16 := by
      refine ⟨?_, ?_⟩
      · first | assumption | rfl | contradiction
      · refine ⟨?_, ?_⟩
        · first | assumption | rfl | contradiction
        · first | assumption | rfl | contradiction

end PtxSim.Formal.Arith
