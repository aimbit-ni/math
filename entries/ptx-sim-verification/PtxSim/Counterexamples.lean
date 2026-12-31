-- SPDX-License-Identifier: MIT
-- Defect witnesses for ptx-sim v0.1.0 (9d59ac9), each next to the behavior of v0.2.0 (24b8292),
-- and one for v0.2.0, repaired in v0.2.1 (e8f4ba5).
-- Pure Lean 4, zero imports.

namespace PtxSim.Formal.Counterexamples

/-! ## 1. `shfl.sync` without the `b[4:0]` mask

PTX reads only the low five bits of the shuffle operand. v0.1.0 used all 32 bits. -/

def subWarpBase (i width : Nat) : Nat := i - i % width

def shflIndexV010 (i arg width : Nat) : Nat := subWarpBase i width + arg % width

def shflBflyV010 (i arg width : Nat) : Nat :=
  if i ^^^ arg < subWarpBase i width + width then i ^^^ arg else i

def shflUpV010 (i arg width : Nat) : Nat :=
  if arg ≤ i - subWarpBase i width then i - arg else i

def shflDownV010 (i arg width : Nat) : Nat :=
  if arg < subWarpBase i width + width - i then i + arg else i

def shflIndexPtx (i arg width : Nat) : Nat := shflIndexV010 i (arg % 32) width
def shflBflyPtx (i arg width : Nat) : Nat := shflBflyV010 i (arg % 32) width
def shflUpPtx (i arg width : Nat) : Nat := shflUpV010 i (arg % 32) width
def shflDownPtx (i arg width : Nat) : Nat := shflDownV010 i (arg % 32) width

/-- Lane 1 with operand 33 should read lane 0. v0.1.0 returned its own value. -/
theorem v010_shfl_bfly_arg33_diverges :
    shflBflyV010 1 33 32 = 1 ∧ shflBflyPtx 1 33 32 = 0 := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem v010_shfl_up_arg33_diverges :
    shflUpV010 1 33 32 = 1 ∧ shflUpPtx 1 33 32 = 0 := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem v010_shfl_down_arg33_diverges :
    shflDownV010 0 33 32 = 0 ∧ shflDownPtx 0 33 32 = 1 := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

/-- The defect needs an operand of at least 32. The index mode was never affected. -/
theorem v010_shfl_agrees_below_32 (i arg width : Nat) :
    (arg < 32 → shflBflyV010 i arg width = shflBflyPtx i arg width ∧
      shflUpV010 i arg width = shflUpPtx i arg width ∧
      shflDownV010 i arg width = shflDownPtx i arg width) ∧
    (width ∣ 32 → shflIndexV010 i arg width = shflIndexPtx i arg width) := by
      refine ⟨?_, ?_⟩
      · intro h
        refine ⟨?_, ?_⟩
        · grind [PtxSim.Formal.Counterexamples.shflBflyV010, PtxSim.Formal.Counterexamples.shflBflyPtx]
        · refine ⟨?_, ?_⟩
          · grind [PtxSim.Formal.Counterexamples.shflUpV010, PtxSim.Formal.Counterexamples.shflUpPtx]
          · grind [PtxSim.Formal.Counterexamples.shflDownV010, PtxSim.Formal.Counterexamples.shflDownPtx]
      · intro h
        simp_all [PtxSim.Formal.Counterexamples.shflIndexV010, PtxSim.Formal.Counterexamples.shflIndexPtx]

/-- PTX itself lets the butterfly leave its sub-warp: lane 16 reads lane 0 at width 16. -/
theorem ptx_shfl_bfly_crosses_subwarp_at_arg16 :
    shflBflyPtx 16 16 16 = 0 ∧ shflBflyPtx 16 16 16 < subWarpBase 16 16 := by
      refine ⟨?_, ?_⟩
      · rfl
      · decide

/-! ## 2. Collective masks on an incomplete warp

v0.1.0 replaced `mask` by `mask & active`. v0.2.0 rejects a mask that names a missing lane. -/

/-- Lanes of warp `w` that exist in a CTA of `count` threads. -/
def activeMask (count w : Nat) : Nat := 2 ^ min (count - 32 * w) 32 - 1

def v010AcceptsMask (active mask lane : Nat) : Bool := (mask &&& active).testBit lane

def v020AcceptsMask (active mask lane : Nat) : Bool :=
  (mask &&& (2 ^ 32 - 1 - active)) == 0 && mask.testBit lane

/-- Lanes named by the mask that do not exist. -/
def missingLanes (active mask : Nat) : List Nat :=
  (List.range 32).filter fun lane => mask.testBit lane && !active.testBit lane

/-- The tail warp of a 37-thread CTA has lanes 0 to 4. A full mask names 27 lanes that do
not exist, and v0.1.0 accepted it on every live lane. -/
theorem v010_tail_warp_accepts_27_missing_lanes :
    activeMask 37 1 = 0x1f ∧
    (∀ lane : Fin 5, v010AcceptsMask 0x1f 0xffffffff lane = true) ∧
    missingLanes 0x1f 0xffffffff = (List.range 27).map (· + 5) := by
      (
        have h1 : PtxSim.Formal.Counterexamples.activeMask 37 1 = 31 := by
          unfold PtxSim.Formal.Counterexamples.activeMask
          simp
        refine ⟨h1, ?_⟩
        have h11 : ∀ (lane : Fin 5), PtxSim.Formal.Counterexamples.v010AcceptsMask 31 4294967295 ↑lane = Bool.true := by
          intro lane
          unfold PtxSim.Formal.Counterexamples.v010AcceptsMask
          grind [PtxSim.Formal.Counterexamples.activeMask]
        refine ⟨h11, ?_⟩
        unfold PtxSim.Formal.Counterexamples.missingLanes
        first | assumption | rfl | contradiction
      )

theorem v020_tail_warp_rejects_full_mask :
    (∀ lane, v020AcceptsMask 0x1f 0xffffffff lane = false) ∧
    (∀ lane : Fin 5, v020AcceptsMask 0x1f 0x1f lane = true) := by
      (
        have h1 : ∀ (lane : Nat), PtxSim.Formal.Counterexamples.v020AcceptsMask 31 4294967295 lane = Bool.false := by
          intro lane
          unfold PtxSim.Formal.Counterexamples.v020AcceptsMask
          simp
        refine ⟨h1, ?_⟩
        intro lane
        unfold PtxSim.Formal.Counterexamples.v020AcceptsMask
        (
          have v010_tail_warp_accepts_27_missing_lanes : PtxSim.Formal.Counterexamples.activeMask 37 1 = 31 ∧ (∀ (lane : Fin 5), PtxSim.Formal.Counterexamples.v010AcceptsMask 31 4294967295 ↑lane = Bool.true) ∧ PtxSim.Formal.Counterexamples.missingLanes 31 4294967295 = List.map (fun x => x + 5) (List.range 27) := by
            have h11 : PtxSim.Formal.Counterexamples.activeMask 37 1 = 31 := by
              unfold PtxSim.Formal.Counterexamples.activeMask
              simp
            refine ⟨h11, ?_⟩
            have h12 : ∀ (lane : Fin 5), PtxSim.Formal.Counterexamples.v010AcceptsMask 31 4294967295 ↑lane = Bool.true := by
              intro lane1
              unfold PtxSim.Formal.Counterexamples.v010AcceptsMask
              grind [PtxSim.Formal.Counterexamples.v020AcceptsMask, PtxSim.Formal.Counterexamples.activeMask]
            refine ⟨h12, ?_⟩
            unfold PtxSim.Formal.Counterexamples.missingLanes
            first | assumption | rfl | contradiction
          exact v010_tail_warp_accepts_27_missing_lanes.2.1 lane
        )
      )

/-! ## 3. Missing barriers around `cp.async`

A CTA of two warps runs one explicit interleaving of actions. Copies land in shared memory
when their group is waited for. A matrix load reads eight rows for a whole warp. The flag
`detect` is off for v0.1.0 and on for v0.2.0. -/

structure Copy where
  addr : Nat
  value : Nat

/-- A landed copy that no CTA barrier has covered. Bit `i` of `visible` is lane `i` of the
writer's warp. -/
structure Landed where
  writer : Nat
  addr : Nat
  visible : Nat

/-- The `cp.async` queue of one thread, oldest group first. -/
structure Queue where
  groups : List (List Copy)
  open_ : List Copy

structure State where
  memory : Nat → Nat
  queue : Nat → Queue
  landed : List Landed
  loaded : List (List Nat)
  error : Bool

inductive Action where
  | issue (tid addr value : Nat)
  | commit (tid : Nat)
  | wait (tid n : Nat)
  | syncWarp (warp mask : Nat)
  | syncThreads
  | ldmatrix (warp : Nat)

def threads : Nat := 64
def allLanes : Nat := 2 ^ 32 - 1
def start : State := ⟨fun _ => 0, fun _ => ⟨[], []⟩, [], [], false⟩

def setQueue (s : State) (tid : Nat) (q : Queue) : State :=
  { s with queue := fun u => if u = tid then q else s.queue u }

def inflightAt (s : State) (addr : Nat) : Bool :=
  (List.range threads).any fun t =>
    ((s.queue t).groups.flatten ++ (s.queue t).open_).any fun c => c.addr == addr

/-- `check_smem_write` of v0.2.0 -/
def writeHazard (s : State) (tid addr : Nat) : Bool :=
  inflightAt s addr || s.landed.any fun r => r.addr == addr &&
    !(r.writer == tid || (r.writer / 32 == tid / 32 && r.visible.testBit (tid % 32)))

/-- `check_smem_read` of v0.2.0 for a load by all lanes of a warp -/
def loadHazard (s : State) (warp addr : Nat) : Bool :=
  inflightAt s addr || s.landed.any fun r => r.addr == addr &&
    !(r.writer / 32 == warp && r.visible &&& allLanes == allLanes)

def land (memory : Nat → Nat) (c : Copy) : Nat → Nat :=
  fun a => if a = c.addr then c.value else memory a

def step (detect : Bool) (s : State) : Action → State
  | .issue tid addr value =>
      { setQueue s tid { s.queue tid with open_ := (s.queue tid).open_ ++ [⟨addr, value⟩] } with
        error := detect && writeHazard s tid addr }
  | .commit tid => setQueue s tid ⟨(s.queue tid).groups ++ [(s.queue tid).open_], []⟩
  | .wait tid n =>
      let q := s.queue tid
      let k := q.groups.length - n
      let done := (q.groups.take k).flatten
      { setQueue s tid { q with groups := q.groups.drop k } with
        memory := done.foldl land s.memory
        landed := s.landed ++ done.map fun c => ⟨tid, c.addr, 2 ^ (tid % 32)⟩ }
  | .syncWarp warp mask =>
      { s with landed := s.landed.map fun r =>
          if r.writer / 32 == warp && mask.testBit (r.writer % 32) then
            { r with visible := r.visible ||| mask }
          else r }
  | .syncThreads => { s with landed := [] }
  | .ldmatrix warp =>
      if detect && (List.range 8).any (loadHazard s warp) then { s with error := true }
      else { s with loaded := s.loaded ++ [(List.range 8).map s.memory] }

/-- An error ends the launch. -/
def run (detect : Bool) (trace : List Action) : State :=
  trace.foldl (fun s a => if s.error then s else step detect s a) start

/-- Lanes 0 to 7 of warp 0 copy one row each, commit it and call `wait_group(n)`. -/
def stage (tile n : Nat) : List Action :=
  (List.range 8).flatMap fun lane =>
    [.issue lane lane (tile + lane), .commit lane, .wait lane n]

def tileRows (tile : Nat) : List Nat := (List.range 8).map (tile + ·)
def staleRows : List Nat := List.replicate 8 0

/-- No `__syncthreads()` between the copies of warp 0 and the load of warp 1. -/
def fifoTrace : List Action := stage 100 0 ++ [.ldmatrix 1]
def reverseTrace : List Action := [.ldmatrix 1] ++ stage 100 0

def v010FifoSeesLandedData : Bool := (run false fifoTrace).loaded == [tileRows 100]
def v010Error : Bool := (run false fifoTrace).error

/-- When warp 0 runs first, the missing barrier has no visible effect in v0.1.0. -/
theorem v010_fifo_hides_missing_barrier :
    v010FifoSeesLandedData = true ∧ v010Error = false := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

/-- When warp 1 runs first, the same program loads the old rows, again without an error. -/
theorem v010_reverse_exposes_stale_rows :
    (run false reverseTrace).loaded = [staleRows] ∧ (run false reverseTrace).error = false ∧
    tileRows 100 ≠ staleRows := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · intro h
          contradiction

/-- v0.2.0 reports the hazard although the data would have been correct. With the barrier the
load succeeds. -/
theorem v020_fifo_flags_missing_barrier :
    (run true fifoTrace).error = true ∧
    (run true (stage 100 0 ++ [.syncThreads, .ldmatrix 1])).error = false ∧
    (run true (stage 100 0 ++ [.syncThreads, .ldmatrix 1])).loaded = [tileRows 100] := by
      refine ⟨?_, ?_⟩
      · decide
      · refine ⟨?_, ?_⟩
        · first | assumption | rfl | contradiction
        · first | assumption | rfl | contradiction

/-- A limit of v0.2.0: it records landed copies but no reads. If the reader runs first, the
stale load goes unreported. -/
theorem v020_reader_first_is_not_flagged :
    (run true reverseTrace).error = false ∧
    (run true reverseTrace).loaded = [staleRows] := by
      refine ⟨?_, ?_⟩
      · decide
      · first | assumption | rfl | contradiction

/-- Inside warp 0 a full `__syncwarp` is enough, and without it v0.2.0 reports the load. -/
theorem intra_warp_load_needs_syncwarp :
    (run false (stage 100 0 ++ [.ldmatrix 0])).error = false ∧
    (run true (stage 100 0 ++ [.ldmatrix 0])).error = true ∧
    (run true (stage 100 0 ++ [.syncWarp 0 allLanes, .ldmatrix 0])).error = false ∧
    (run true (stage 100 0 ++ [.syncWarp 0 allLanes, .ldmatrix 0])).loaded = [tileRows 100] := by
  refine ⟨?_, ?_⟩
  · first | assumption | rfl | contradiction
  · refine ⟨?_, ?_⟩
    · first | assumption | rfl | contradiction
    · refine ⟨?_, ?_⟩
      · first | assumption | rfl | contradiction
      · first | assumption | rfl | contradiction

/-- `wait_group(1)` after a single commit retires nothing, and a CTA barrier does not help.
v0.1.0 loaded the old rows. v0.2.0 reports the copy in flight. -/
theorem wait_group_one_leaves_only_group_in_flight :
    (run false (stage 100 1 ++ [.syncThreads, .ldmatrix 0])).loaded = [staleRows] ∧
    (run false (stage 100 1 ++ [.syncThreads, .ldmatrix 0])).error = false ∧
    (run true (stage 100 1 ++ [.syncThreads, .ldmatrix 0])).error = true := by
      refine ⟨?_, ?_⟩
      · first | assumption | rfl | contradiction
      · refine ⟨?_, ?_⟩
        · first | assumption | rfl | contradiction
        · first | assumption | rfl | contradiction

/-- Both warps should load tile 100. Warp 0 loads it and stages tile 200 into the same rows
before warp 1 has read them. -/
def overwriteTrace (consumed : List Action) : List Action :=
  stage 100 0 ++ [.syncThreads, .ldmatrix 0] ++ consumed ++ stage 200 0

/-- Without a barrier after the reads, warp 1 of v0.1.0 silently loads the wrong tile. v0.2.0
reports it. If warp 1 reads before that barrier, both loads are correct. -/
theorem missing_consumed_barrier_overwrites_tile :
    (run false (overwriteTrace [] ++ [.ldmatrix 1])).loaded = [tileRows 100, tileRows 200] ∧
    (run false (overwriteTrace [] ++ [.ldmatrix 1])).error = false ∧
    (run true (overwriteTrace [] ++ [.ldmatrix 1])).error = true ∧
    (run true (overwriteTrace [.ldmatrix 1, .syncThreads])).error = false ∧
    (run true (overwriteTrace [.ldmatrix 1, .syncThreads])).loaded =
      [tileRows 100, tileRows 100] := by
        refine ⟨?_, ?_⟩
        · first | assumption | rfl | contradiction
        · refine ⟨?_, ?_⟩
          · first | assumption | rfl | contradiction
          · refine ⟨?_, ?_⟩
            · ((try simp only [*]); decide +kernel)
            · refine ⟨?_, ?_⟩
              · ((try simp only [*]); decide +kernel)
              · ((try simp only [*]); decide +kernel)

/-! ## 4. Pointer checks of `check_warp_smem_access` -/

def accessWidth (bytes : Nat) : Bool := [1, 2, 4, 8, 16].contains bytes

/-- `ptr - base` on 64-bit unsigned integers -/
def offset64 (base ptr : Nat) : Nat := (ptr + 2 ^ 64 - base) % 2 ^ 64

/-- 32-bit words touched by an access -/
def wordsTouched (offset bytes : Nat) : List Nat :=
  (List.range ((offset + bytes - 1) / 4 - offset / 4 + 1)).map (offset / 4 + ·)

/-- v0.1.0 checked the width only. -/
def v010AcceptsPointer (_base _ptr bytes : Nat) : Bool := accessWidth bytes

def v020AcceptsPointer (base ptr bytes : Nat) : Bool :=
  accessWidth bytes && base != 0 && ptr != 0 && decide (base ≤ ptr) && ptr % bytes == 0

/-- A pointer 16 bytes below the base wrapped to an offset just below 2^64. -/
theorem v010_pointer_below_base_wraps :
    v010AcceptsPointer 32 16 4 = true ∧ offset64 32 16 = 2 ^ 64 - 16 := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

/-- A misaligned 4-byte access was accepted and charged to two banks. -/
theorem v010_accepts_misaligned_word :
    v010AcceptsPointer 16 18 4 = true ∧ wordsTouched (offset64 16 18) 4 = [0, 1] := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

/-- v0.2.0 rejects both witnesses. Whatever it accepts has an exact offset. -/
theorem v020_pointer_guard :
    v020AcceptsPointer 32 16 4 = false ∧ v020AcceptsPointer 16 18 4 = false ∧
    v020AcceptsPointer 16 20 4 = true ∧
    ∀ base ptr bytes, ptr < 2 ^ 64 → v020AcceptsPointer base ptr bytes = true →
      offset64 base ptr = ptr - base := by
        refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · rfl
          · refine ⟨?_, ?_⟩
            · rfl
            · intro base
              intro ptr
              intro bytes
              intro h
              intro h1
              fun_induction Nat.sub ptr base <;> simp_all [PtxSim.Formal.Counterexamples.offset64, PtxSim.Formal.Counterexamples.v020AcceptsPointer]
              rename_i x b
              obtain ⟨h1a, h1b⟩ := h1
              obtain ⟨h1aa, h1ab⟩ := h1a
              omega

/-! ## 5. Total bank conflicts against replays of the worst bank

v0.1.0 exposed only the total. Eight rows with a 32-byte stride supply four words each. -/

def loadWords (stride : Nat) : List Nat :=
  (List.range 8).flatMap fun r => (List.range 4).map fun w => stride / 4 * r + w

def bankWays (words : List Nat) (bank : Nat) : Nat :=
  (words.eraseDups.filter fun w => w % 32 == bank).length

def totalBankConflicts (words : List Nat) : Nat :=
  ((List.range 32).map fun b => bankWays words b - 1).sum

def wavefrontReplays (words : List Nat) : Nat :=
  ((List.range 32).map (bankWays words)).foldl max 0 - 1

/-- Sixteen banks are hit twice at once and the other sixteen stay idle: 16 conflicts, but a
single replay. -/
theorem unswizzled_x1_conflicts_exceed_replays :
    totalBankConflicts (loadWords 32) = 16 ∧ wavefrontReplays (loadWords 32) = 1 ∧
    ((List.range 32).filter fun b => bankWays (loadWords 32) b == 2).length = 16 ∧
    ((List.range 32).filter fun b => bankWays (loadWords 32) b == 0).length = 16 := by
      refine ⟨?_, ?_⟩
      · first | assumption | rfl | contradiction
      · refine ⟨?_, ?_⟩
        · first | assumption | rfl | contradiction
        · refine ⟨?_, ?_⟩
          · first | assumption | rfl | contradiction
          · first | assumption | rfl | contradiction

/-! ## 6. `cp_async_wait_group` without an upper bound

The device bridge of ptx-sim accepts the counts 0 to 7 in every version. The host simulator of
v0.1.0 and v0.2.0 rejected negative counts only. v0.2.1 (e8f4ba5) checks both ends. -/

/-- The range of the operand of `cp.async.wait_group` that the device bridge enforces. -/
def ptxValidWaitGroup (n : Int) : Bool := decide (0 ≤ n ∧ n ≤ 7)

/-- v0.2.0 throws if `n < 0`. -/
def v020AcceptsWaitGroup (n : Int) : Bool := !decide (n < 0)

/-- v0.2.1 throws if `n < 0 || n > 7`. -/
def v021AcceptsWaitGroup (n : Int) : Bool := !(decide (n < 0) || decide (n > 7))

/-- The host accepted a count of eight, which the device bridge rejects. -/
theorem v020_accepts_wait_group_8 :
    v020AcceptsWaitGroup 8 = true ∧ ptxValidWaitGroup 8 = false := by simp [v020AcceptsWaitGroup, ptxValidWaitGroup]

/-- The defect of v0.2.0 is exactly the counts above seven. -/
theorem v020_wait_group_defect_iff (n : Int) :
    (v020AcceptsWaitGroup n = true ∧ ptxValidWaitGroup n = false) ↔ 7 < n := by
      constructor
      · simp_all [v020AcceptsWaitGroup, ptxValidWaitGroup]
      · intro h
        refine ⟨?_, ?_⟩
        · grind [v020AcceptsWaitGroup]
        · simp_all [ptxValidWaitGroup]

/-- Since v0.2.1 host and device accept the same counts. -/
theorem v021_wait_group_matches_ptx (n : Int) :
    v021AcceptsWaitGroup n = ptxValidWaitGroup n ∧
    (v021AcceptsWaitGroup n = true ↔ 0 ≤ n ∧ n ≤ 7) := by
      refine ⟨?_, ?_⟩
      · grind [PtxSim.Formal.Counterexamples.v021AcceptsWaitGroup, PtxSim.Formal.Counterexamples.ptxValidWaitGroup]
      · constructor
        · intro h
          refine ⟨?_, ?_⟩
          · simp_all [PtxSim.Formal.Counterexamples.v021AcceptsWaitGroup]
          · simp_all [PtxSim.Formal.Counterexamples.v021AcceptsWaitGroup]
        · intro h
          obtain ⟨ha, hb⟩ := h
          simp_all [PtxSim.Formal.Counterexamples.v021AcceptsWaitGroup]

end PtxSim.Formal.Counterexamples
