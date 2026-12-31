-- SPDX-License-Identifier: MIT
namespace PtxSim.Formal.Pipeline

/-! ## The cp.async queue of one thread -/

/-- Copies of one thread, oldest first. `retired` logs every copy that has landed. -/
structure AsyncState where
  committed : List (List Nat)
  current : List Nat
  retired : List Nat

namespace AsyncState

def empty : AsyncState := ⟨[], [], []⟩

/-- Copies that may still be writing shared memory, in issue order. -/
def inflight (s : AsyncState) : List Nat := s.committed.flatten ++ s.current

def issue (c : Nat) (s : AsyncState) : AsyncState :=
  { s with current := s.current ++ [c] }

/-- Close the current group. Without new copies this adds an empty group. -/
def commitGroup (s : AsyncState) : AsyncState :=
  { s with committed := s.committed ++ [s.current], current := [] }

/-- Retire the oldest groups until at most `n` remain. -/
def waitGroup (n : Nat) (s : AsyncState) : AsyncState :=
  { committed := s.committed.drop (s.committed.length - n)
    current := s.current
    retired := s.retired ++ (s.committed.take (s.committed.length - n)).flatten }

def waitAll (s : AsyncState) : AsyncState := waitGroup 0 (commitGroup s)

end AsyncState

theorem waitAll_eq (s : AsyncState) :
    s.waitAll = ⟨[], [], s.retired ++ (s.committed.flatten ++ s.current)⟩ := by grind [AsyncState.waitAll, AsyncState.waitGroup, AsyncState.commitGroup]

/-- `wait_all` leaves nothing in flight and lands every copy in issue order. -/
theorem waitAll_retires_everything (s : AsyncState) :
    s.waitAll.inflight = [] ∧ s.waitAll.retired = s.retired ++ s.inflight := by
      refine ⟨?_, ?_⟩
      · simp only [waitAll_eq]
        simp [AsyncState.inflight]
      · simp only [waitAll_eq, AsyncState.inflight]

theorem foldl_issue (cs : List Nat) (s : AsyncState) :
    cs.foldl (fun s c => s.issue c) s = ⟨s.committed, s.current ++ cs, s.retired⟩ := by induction cs generalizing s <;> simp_all [AsyncState.issue]

theorem foldl_issue_empty (cs : List Nat) :
    cs.foldl (fun s c => s.issue c) AsyncState.empty = ⟨[], cs, []⟩ := by exact foldl_issue cs _

theorem waitGroup_no_groups (cur done : List Nat) (n : Nat) :
    AsyncState.waitGroup n ⟨[], cur, done⟩ = ⟨[], cur, done⟩ := by simp [AsyncState.waitGroup]

/-- Copies that were never committed belong to no group, so no wait retires them. -/
theorem waitGroup_ignores_uncommitted (cs : List Nat) (n : Nat) :
    let s := cs.foldl (fun s c => s.issue c) AsyncState.empty
    (s.waitGroup n).retired = [] ∧ (s.waitGroup n).inflight = cs := by
      refine ⟨?_, ?_⟩
      · have := @foldl_issue_empty
        have := @waitGroup_no_groups
        grind (splits := 4) (ematch := 3)
      · grind [AsyncState.inflight, AsyncState.waitGroup, foldl_issue_empty, waitGroup_no_groups, AsyncState.inflight, foldl_issue]

/-- A wait on any queue keeps the uncommitted copies in flight. -/
theorem waitGroup_keeps_current (s : AsyncState) (n : Nat) :
    (s.waitGroup n).current = s.current := by rfl

/-- At most `n` groups survive `wait_group(n)`. -/
theorem waitGroup_bound (s : AsyncState) (n : Nat) :
    (s.waitGroup n).committed.length = min n s.committed.length := by grind [AsyncState.waitGroup]

/-- The double-buffer wait: the newest group stays, all older ones land in order. -/
theorem waitGroup_one_keeps_newest (gs : List (List Nat)) (g cur done : List Nat) :
    AsyncState.waitGroup 1 ⟨gs ++ [g], cur, done⟩ = ⟨[g], cur, done ++ gs.flatten⟩ := by fun_induction List.flatten gs <;> simp_all [PtxSim.Formal.Pipeline.AsyncState.waitGroup]

theorem flatten_take_drop_append (l : List (List Nat)) (k : Nat) (x : List Nat) :
    (l.take k).flatten ++ ((l.drop k).flatten ++ x) = l.flatten ++ x := by fun_induction List.take k l <;> simp_all

/-- A wait moves copies from the queue to the log. It never drops or reorders one. -/
theorem waitGroup_fifo (s : AsyncState) (n : Nat) :
    (s.waitGroup n).retired ++ (s.waitGroup n).inflight = s.retired ++ s.inflight := by simp only [AsyncState.waitGroup, AsyncState.inflight, flatten_take_drop_append, List.append_assoc]

/-! ## The hazard detector -/

/-- A landed copy that no CTA barrier has covered yet. Bit `i` of `warpVisible`
says that lane `i` of the writer's warp may read it. -/
structure RetiredCopy where
  writer : Nat
  addr : Nat
  warpVisible : Nat

def allLanes : Nat := 2 ^ 32 - 1

namespace RetiredCopy

def fresh (writer addr : Nat) : RetiredCopy := ⟨writer, addr, 2 ^ (writer % 32)⟩

def syncWarp (wid mask : Nat) (r : RetiredCopy) : RetiredCopy :=
  if r.writer / 32 = wid ∧ mask.testBit (r.writer % 32) = true then
    { r with warpVisible := r.warpVisible ||| mask }
  else r

def visibleTo (reader : Nat) (r : RetiredCopy) : Bool :=
  r.writer / 32 == reader / 32 && r.warpVisible.testBit (reader % 32)

end RetiredCopy

/-- Shared-memory state of a CTA with `count` threads. Copies are named by target address. -/
structure Cta where
  count : Nat
  queue : Nat → AsyncState
  records : List RetiredCopy

inductive Op where
  | issue (t addr : Nat)
  | commit (t : Nat)
  | wait (t n : Nat)
  | syncWarp (wid mask : Nat)
  | syncThreads

namespace Cta

def init (count : Nat) : Cta := ⟨count, fun _ => AsyncState.empty, []⟩

def setQueue (c : Cta) (t : Nat) (q : AsyncState) : Cta :=
  { c with queue := fun u => if u = t then q else c.queue u }

/-- The copies that `wait_group(n)` of thread `t` lands now. -/
def landing (c : Cta) (t n : Nat) : List Nat :=
  ((c.queue t).committed.take ((c.queue t).committed.length - n)).flatten

def step (c : Cta) : Op → Cta
  | .issue t a => c.setQueue t ((c.queue t).issue a)
  | .commit t => c.setQueue t (c.queue t).commitGroup
  | .wait t n =>
      { c.setQueue t ((c.queue t).waitGroup n) with
        records := c.records ++ (c.landing t n).map (RetiredCopy.fresh t) }
  | .syncWarp wid mask => { c with records := c.records.map (RetiredCopy.syncWarp wid mask) }
  | .syncThreads => { c with records := [] }

def run (c : Cta) (ops : List Op) : Cta := ops.foldl step c

def inflightAt (c : Cta) (a : Nat) : Bool :=
  (List.range c.count).any fun t => (c.queue t).inflight.contains a

def recordHazard (c : Cta) (reader a : Nat) : Bool :=
  c.records.any fun r => r.addr == a && !r.visibleTo reader

/-- `true` reports a hazard. -/
def checkSmemRead (c : Cta) (reader a : Nat) : Bool :=
  c.inflightAt a || c.recordHazard reader a

end Cta

theorem inflightAt_iff (c : Cta) (a : Nat) :
    c.inflightAt a = true ↔ ∃ t, t < c.count ∧ a ∈ (c.queue t).inflight := by simp [Cta.inflightAt]

theorem recordHazard_iff (c : Cta) (reader a : Nat) :
    c.recordHazard reader a = true ↔
      ∃ r ∈ c.records, r.addr = a ∧ r.visibleTo reader = false := by simp [Cta.recordHazard]

theorem inflightAt_false_iff (c : Cta) (a : Nat) :
    c.inflightAt a = false ↔ ∀ t, t < c.count → a ∉ (c.queue t).inflight := by simp [Cta.inflightAt]

theorem recordHazard_false_iff (c : Cta) (reader a : Nat) :
    c.recordHazard reader a = false ↔
      ∀ r ∈ c.records, r.addr = a → r.visibleTo reader = true := by simp [Cta.recordHazard]

theorem check_of_inflight (c : Cta) (t reader a : Nat) (ht : t < c.count)
    (ha : a ∈ (c.queue t).inflight) : c.checkSmemRead reader a = true := by
      rw [Cta.checkSmemRead]
      have := @inflightAt_iff
      grind (splits := 4) (ematch := 3)

theorem check_of_record (c : Cta) (reader : Nat) (r : RetiredCopy) (hr : r ∈ c.records)
    (hv : r.visibleTo reader = false) : c.checkSmemRead reader r.addr = true := by
      simp only [PtxSim.Formal.Pipeline.Cta.checkSmemRead]
      rw [← PtxSim.Formal.Pipeline.Cta.checkSmemRead]
      grind [PtxSim.Formal.Pipeline.Cta.checkSmemRead, PtxSim.Formal.Pipeline.RetiredCopy.visibleTo, PtxSim.Formal.Pipeline.recordHazard_false_iff, PtxSim.Formal.Pipeline.recordHazard_iff, PtxSim.Formal.Pipeline.inflightAt_iff, PtxSim.Formal.Pipeline.check_of_inflight, PtxSim.Formal.Pipeline.Cta.checkSmemRead, PtxSim.Formal.Pipeline.inflightAt_false_iff, PtxSim.Formal.Pipeline.waitAll_eq, PtxSim.Formal.Pipeline.foldl_issue]

theorem check_clear_iff (c : Cta) (reader a : Nat) :
    c.checkSmemRead reader a = false ↔
      (∀ t, t < c.count → a ∉ (c.queue t).inflight) ∧
      ∀ r ∈ c.records, r.addr = a → r.visibleTo reader = true := by
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · simp_all [Cta.checkSmemRead, inflightAt_false_iff]
          · simp_all [recordHazard_false_iff, Cta.checkSmemRead]
        · simp only [Cta.checkSmemRead]
          rw [← Cta.checkSmemRead]
          (
            simp only [Cta.checkSmemRead]
            rw [← Cta.checkSmemRead]
            grind [Cta.checkSmemRead, RetiredCopy.visibleTo, recordHazard_false_iff, recordHazard_iff, inflightAt_iff, check_of_inflight, Cta.checkSmemRead, inflightAt_false_iff, waitAll_eq, foldl_issue]
          )

/-- A CTA barrier never drains a queue. Only a wait does. -/
theorem barrier_keeps_inflight (c : Cta) (t a : Nat) :
    ((c.step .syncThreads).queue t).inflight = (c.queue t).inflight ∧
    (c.step .syncThreads).inflightAt a = c.inflightAt a := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

/-- Reading a copy in flight is reported for every reader, even right after a barrier. -/
theorem inflight_read_detected (c : Cta) (t reader a : Nat) (ht : t < c.count)
    (ha : a ∈ (c.queue t).inflight) :
    (c.step .syncThreads).checkSmemRead reader a = true := by exact check_of_inflight _ t reader a ht ha

theorem syncWarp_writer (wid mask : Nat) (r : RetiredCopy) :
    (r.syncWarp wid mask).writer = r.writer ∧ (r.syncWarp wid mask).addr = r.addr := by
      refine ⟨?_, ?_⟩
      · grind [RetiredCopy.syncWarp, RetiredCopy.syncWarp]
      · grind [RetiredCopy.syncWarp, RetiredCopy.syncWarp]

theorem syncWarp_keeps_visible (wid mask reader : Nat) (r : RetiredCopy)
    (h : r.visibleTo reader = true) : (r.syncWarp wid mask).visibleTo reader = true := by grind [RetiredCopy.syncWarp, RetiredCopy.visibleTo, syncWarp_writer, RetiredCopy.syncWarp]

theorem syncWarp_own (wid mask : Nat) (r : RetiredCopy) (h : r.visibleTo r.writer = true) :
    (r.syncWarp wid mask).visibleTo (r.syncWarp wid mask).writer = true := by
      simp only [syncWarp_writer]
      apply syncWarp_keeps_visible <;> assumption

/-- What every executed step preserves holds after the whole run. -/
theorem run_invariant (P : Cta → Prop) (ops : List Op) (c : Cta)
    (step : ∀ op ∈ ops, ∀ c, P c → P (c.step op)) (start : P c) : P (c.run ops) := by
      simp only [PtxSim.Formal.Pipeline.Cta.run]
      induction ops generalizing c <;> simp_all [PtxSim.Formal.Pipeline.Cta.step]

/-- Every record is visible to its own writer. -/
def OwnVisible (rs : List RetiredCopy) : Prop := ∀ r ∈ rs, r.visibleTo r.writer = true

theorem own_append (rs : List RetiredCopy) (t : Nat) (as : List Nat) (h : OwnVisible rs) :
    OwnVisible (rs ++ as.map (RetiredCopy.fresh t)) := by
      have h_1 := by unfold PtxSim.Formal.Pipeline.OwnVisible at h; exact h
      fun_induction List.map (PtxSim.Formal.Pipeline.RetiredCopy.fresh t) as <;> simp_all [PtxSim.Formal.Pipeline.OwnVisible, PtxSim.Formal.Pipeline.RetiredCopy.fresh, PtxSim.Formal.Pipeline.RetiredCopy.visibleTo]
      rename_i head tail h
      intro r
      intro h1
      grind (splits := 4) (ematch := 3)

theorem own_map (rs : List RetiredCopy) (wid mask : Nat) (h : OwnVisible rs) :
    OwnVisible (rs.map (RetiredCopy.syncWarp wid mask)) := by
      have h_1 := by unfold OwnVisible at h; exact h
      simp only [OwnVisible]
      have := @syncWarp_own
      grind (splits := 4) (ematch := 3)

theorem own_nil : OwnVisible [] := by simp [OwnVisible]

theorem own_step (op : Op) (c : Cta) (h : OwnVisible c.records) :
    OwnVisible (c.step op).records := by
      cases op
      · first | assumption | rfl | contradiction
      · first | assumption | rfl | contradiction
      · apply own_append <;> assumption
      · apply own_map <;> assumption
      · exact own_nil

def CtaOwnVisible (c : Cta) : Prop := OwnVisible c.records

theorem own_run (ops : List Op) (c : Cta) (h : CtaOwnVisible c) :
    CtaOwnVisible (c.run ops) := by
      apply run_invariant
      · intro op
        intro h1
        apply own_step
      · first | assumption | rfl | contradiction

theorem own_init (count : Nat) : CtaOwnVisible (Cta.init count) := by
  (
    unfold CtaOwnVisible
    exact own_nil
  )

theorem own_always (count : Nat) (ops : List Op) :
    CtaOwnVisible ((Cta.init count).run ops) := by exact own_run ops _ (own_init count)

/-- In every execution, a record stays readable by its own writer. -/
theorem writer_always_visible (count : Nat) (ops : List Op) (r : RetiredCopy)
    (hr : r ∈ ((Cta.init count).run ops).records) : r.visibleTo r.writer = true := by apply own_always <;> assumption

/-- Self-read freedom: landed bytes written only by `t` never alarm `t`, with or without barriers. -/
theorem self_read_no_hazard (count : Nat) (ops : List Op) (t a : Nat)
    (own : ∀ r ∈ ((Cta.init count).run ops).records, r.addr = a → r.writer = t) :
    ((Cta.init count).run ops).recordHazard t a = false := by
      simp only [recordHazard_false_iff]
      intro r
      intro h
      have h_inst := writer_always_visible count ops r h
      grind (splits := 4) (ematch := 3)

theorem syncWarp_new_lane (wid mask lane : Nat) (r : RetiredCopy)
    (h : (r.syncWarp wid mask).warpVisible.testBit lane = true) :
    r.warpVisible.testBit lane = true ∨
      (r.writer / 32 = wid ∧ mask.testBit (r.writer % 32) = true ∧
        mask.testBit lane = true) := by grind [RetiredCopy.syncWarp, RetiredCopy.visibleTo, syncWarp_writer, RetiredCopy.syncWarp]

/-- `r'` is the record `r` after `ops`: same copy, and each new lane comes from a mask
that also covers the writer. -/
def Descends (ops : List Op) (r r' : RetiredCopy) : Prop :=
  r'.writer = r.writer ∧ r'.addr = r.addr ∧
    ∀ lane, r'.warpVisible.testBit lane = true →
      r.warpVisible.testBit lane = true ∨
      ∃ mask, Op.syncWarp (r.writer / 32) mask ∈ ops ∧
        mask.testBit (r.writer % 32) = true ∧ mask.testBit lane = true

theorem descends_refl (ops : List Op) (r : RetiredCopy) : Descends ops r r := by simp_all [Descends]

theorem descends_syncWarp (ops : List Op) (wid mask : Nat) (r r₁ : RetiredCopy)
    (hop : Op.syncWarp wid mask ∈ ops) (h : Descends ops r r₁) :
    Descends ops r (r₁.syncWarp wid mask) := by
      (
        have h_1 := h.right.right
        have h_2 := h.left
        have h_3 := h.right.left
      )
      have := @Descends
      have := @syncWarp_new_lane
      have := @syncWarp_writer
      rw [Descends]
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · refine ⟨?_, ?_⟩
        · grind (splits := 4) (ematch := 3)
        · intro lane
          intro h1
          grind (splits := 4) (ematch := 3)

/-- Some record of `c` is what `ops` made of `r`. -/
def Alive (ops : List Op) (r : RetiredCopy) (c : Cta) : Prop :=
  ∃ r' ∈ c.records, Descends ops r r'

theorem alive_wait (ops : List Op) (r : RetiredCopy) (c : Cta) (t n : Nat)
    (alive : Alive ops r c) : Alive ops r (c.step (.wait t n)) := by
      simp only [Alive, Cta.step] at *
      grind (splits := 4) (ematch := 3)

theorem syncWarp_mem (c : Cta) (wid mask : Nat) (r : RetiredCopy) (h : r ∈ c.records) :
    r.syncWarp wid mask ∈ (c.step (.syncWarp wid mask)).records := by exact List.mem_map_of_mem h

theorem alive_syncWarp (ops : List Op) (r : RetiredCopy) (c : Cta) (wid mask : Nat)
    (hop : Op.syncWarp wid mask ∈ ops) (alive : Alive ops r c) :
    Alive ops r (c.step (.syncWarp wid mask)) := by
      (
        obtain ⟨r', h, h1⟩ := alive
        unfold Alive
        exact ⟨_, syncWarp_mem c wid mask r' h, descends_syncWarp ops wid mask r r' hop h1⟩
      )

theorem alive_step (op : Op) (c : Cta) (ops : List Op) (r : RetiredCopy)
    (alive : Alive ops r c) (h : op ≠ .syncThreads) (hop : op ∈ ops) :
    Alive ops r (c.step op) := by
      cases op
      · first | assumption | rfl | contradiction
      · first | assumption | rfl | contradiction
      · apply alive_wait <;> assumption
      · apply alive_syncWarp <;> assumption
      · exact False.elim (h (Eq.refl Op.syncThreads))

theorem alive_start (ops : List Op) (r : RetiredCopy) (c : Cta) (hr : r ∈ c.records) :
    Alive ops r c := by
      (
        unfold Alive
        exact ⟨r, hr, descends_refl ops r⟩
      )

theorem alive_run (ops : List Op) (r : RetiredCopy) (c : Cta) (hr : r ∈ c.records)
    (h : Op.syncThreads ∉ ops) : Alive ops r (c.run ops) := by
      apply run_invariant
      · intro op
        intro h1
        intro c1
        intro h2
        apply alive_step
        · first | assumption | rfl | contradiction
        · intro h3
          subst h3
          exact of_eq_true (Eq.trans (Eq.symm (eq_false h)) (eq_true h1))
        · first | assumption | rfl | contradiction
      · apply alive_start <;> assumption

/-- Without a CTA barrier, a landed copy stays recorded and its visible lanes stay
within its warp's masks that contain the writer. -/
theorem record_survives (c : Cta) (ops : List Op) (r : RetiredCopy) (hr : r ∈ c.records)
    (noBarrier : Op.syncThreads ∉ ops) :
    ∃ r' ∈ (c.run ops).records, r'.writer = r.writer ∧ r'.addr = r.addr ∧
      ∀ lane, r'.warpVisible.testBit lane = true →
        r.warpVisible.testBit lane = true ∨
        ∃ mask, Op.syncWarp (r.writer / 32) mask ∈ ops ∧
          mask.testBit (r.writer % 32) = true ∧ mask.testBit lane = true := by
            (
              obtain ⟨r', hw, hw1⟩ := alive_run ops r c hr noBarrier
              exact ⟨r', hw, hw1.1, hw1.2⟩
            )

theorem other_warp_not_visible (r : RetiredCopy) (reader : Nat)
    (h : r.writer / 32 ≠ reader / 32) : r.visibleTo reader = false := by
      rw [RetiredCopy.visibleTo]
      grind (splits := 4) (ematch := 3)

theorem check_of_hidden_record (c : Cta) (reader a : Nat)
    (h : ∃ r ∈ c.records, r.addr = a ∧ r.visibleTo reader = false) :
    c.checkSmemRead reader a = true := by
      obtain ⟨r, hw⟩ := h
      obtain ⟨hwa, hwb⟩ := hw
      obtain ⟨hwba, hwbb⟩ := hwb
      subst hwba
      apply check_of_record <;> assumption

theorem cross_warp_hidden (c : Cta) (ops : List Op) (r : RetiredCopy) (reader : Nat)
    (hr : r ∈ c.records) (other : r.writer / 32 ≠ reader / 32)
    (noBarrier : Op.syncThreads ∉ ops) :
    ∃ r' ∈ (c.run ops).records, r'.addr = r.addr ∧ r'.visibleTo reader = false := by
      (
        obtain ⟨r', hw, hw1, hw2, hw3⟩ := record_survives c ops r hr noBarrier
        exact ⟨r', hw, hw2, other_warp_not_visible r' reader fun h => other (by omega)⟩
      )

/-- A cross-warp read without a CTA barrier is always reported, whatever else ran. -/
theorem cross_warp_race_detected (c : Cta) (ops : List Op) (r : RetiredCopy) (reader : Nat)
    (hr : r ∈ c.records) (other : r.writer / 32 ≠ reader / 32)
    (noBarrier : Op.syncThreads ∉ ops) :
    (c.run ops).checkSmemRead reader r.addr = true := by exact check_of_hidden_record _ reader _ (cross_warp_hidden c ops r reader hr other noBarrier)

theorem fresh_lane (writer addr lane : Nat) :
    (RetiredCopy.fresh writer addr).warpVisible.testBit lane = true ↔ lane = writer % 32 := by
      constructor
      · have := @Nat.testBit_two_pow
        simp_all [RetiredCopy.fresh]
      · intro h
        subst h
        simp [RetiredCopy.fresh]

theorem fresh_record_hidden (ops : List Op) (writer reader a : Nat) (r' : RetiredCopy)
    (same : writer / 32 = reader / 32) (ne : writer ≠ reader)
    (noWarp : ∀ mask, Op.syncWarp (writer / 32) mask ∈ ops →
      ¬ (mask.testBit (writer % 32) = true ∧ mask.testBit (reader % 32) = true))
    (h : ∀ lane, r'.warpVisible.testBit lane = true →
      (RetiredCopy.fresh writer a).warpVisible.testBit lane = true ∨
      ∃ mask, Op.syncWarp (writer / 32) mask ∈ ops ∧
        mask.testBit (writer % 32) = true ∧ mask.testBit lane = true) :
    r'.visibleTo reader = false := by
      have := @fresh_lane
      (
        rw [RetiredCopy.visibleTo]
        grind (splits := 4) (ematch := 3)
      )

theorem intra_warp_hidden (c : Cta) (ops : List Op) (writer reader a : Nat)
    (hr : RetiredCopy.fresh writer a ∈ c.records)
    (same : writer / 32 = reader / 32) (ne : writer ≠ reader)
    (noBarrier : Op.syncThreads ∉ ops)
    (noWarp : ∀ mask, Op.syncWarp (writer / 32) mask ∈ ops →
      ¬ (mask.testBit (writer % 32) = true ∧ mask.testBit (reader % 32) = true)) :
    ∃ r' ∈ (c.run ops).records, r'.addr = a ∧ r'.visibleTo reader = false := by
      (
        obtain ⟨r', hw, hw1, hw2, hw3⟩ := record_survives c ops _ hr noBarrier
        exact ⟨r', hw, hw2, fresh_record_hidden ops writer reader a r' same ne noWarp hw3⟩
      )

/-- Inside a warp, a read is always reported unless one barrier covered both lanes. -/
theorem intra_warp_race_detected (c : Cta) (ops : List Op) (writer reader a : Nat)
    (hr : RetiredCopy.fresh writer a ∈ c.records)
    (same : writer / 32 = reader / 32) (ne : writer ≠ reader)
    (noBarrier : Op.syncThreads ∉ ops)
    (noWarp : ∀ mask, Op.syncWarp (writer / 32) mask ∈ ops →
      ¬ (mask.testBit (writer % 32) = true ∧ mask.testBit (reader % 32) = true)) :
    (c.run ops).checkSmemRead reader a = true := by exact check_of_hidden_record _ reader a (intra_warp_hidden c ops writer reader a hr same ne noBarrier noWarp)

theorem barrier_recordHazard (c : Cta) (reader a : Nat) :
    (c.step .syncThreads).recordHazard reader a = false := by first | assumption | rfl | contradiction

/-- After a CTA barrier only copies still in flight can alarm. Landed ones never do. -/
theorem cta_barrier_no_false_positive (c : Cta) (reader a : Nat) :
    (c.step .syncThreads).checkSmemRead reader a = c.inflightAt a := by grind [Cta.checkSmemRead, Cta.step, Cta.inflightAt, barrier_keeps_inflight, barrier_recordHazard]

theorem allLanes_testBit (lane : Nat) : allLanes.testBit lane = decide (lane < 32) := by exact Nat.testBit_two_pow_sub_one _ lane

theorem full_syncWarp_visible (r : RetiredCopy) (reader : Nat)
    (h : r.writer / 32 = reader / 32) :
    (r.syncWarp (reader / 32) allLanes).visibleTo reader = true := by
      have := @PtxSim.Formal.Pipeline.RetiredCopy.syncWarp
      have := @PtxSim.Formal.Pipeline.RetiredCopy.visibleTo
      have := @Nat.testBit_or
      have := @PtxSim.Formal.Pipeline.allLanes_testBit
      grind [PtxSim.Formal.Pipeline.RetiredCopy.visibleTo, PtxSim.Formal.Pipeline.RetiredCopy.syncWarp, PtxSim.Formal.Pipeline.allLanes, PtxSim.Formal.Pipeline.syncWarp_new_lane, PtxSim.Formal.Pipeline.other_warp_not_visible, PtxSim.Formal.Pipeline.record_survives, PtxSim.Formal.Pipeline.RetiredCopy.visibleTo, PtxSim.Formal.Pipeline.check_of_hidden_record, PtxSim.Formal.Pipeline.cross_warp_hidden, PtxSim.Formal.Pipeline.RetiredCopy.syncWarp, PtxSim.Formal.Pipeline.writer_always_visible]

theorem full_syncWarp_records (c : Cta) (wid reader a : Nat) (hreader : reader / 32 = wid)
    (own : ∀ r ∈ c.records, r.addr = a → r.writer / 32 = wid) :
    ∀ r ∈ c.records.map (RetiredCopy.syncWarp wid allLanes),
      r.addr = a → r.visibleTo reader = true := by
        have := @full_syncWarp_visible
        have := @syncWarp_writer
        grind (splits := 4) (ematch := 3)

theorem full_syncWarp_recordHazard (c : Cta) (wid reader a : Nat) (hreader : reader / 32 = wid)
    (own : ∀ r ∈ c.records, r.addr = a → r.writer / 32 = wid) :
    (c.step (.syncWarp wid allLanes)).recordHazard reader a = false := by exact (recordHazard_false_iff _ reader a).2 (full_syncWarp_records c wid reader a hreader own)

theorem check_of_parts (c : Cta) (reader a : Nat) (h₁ : c.inflightAt a = false)
    (h₂ : c.recordHazard reader a = false) : c.checkSmemRead reader a = false := by simp [Cta.checkSmemRead, h₁, h₂]

/-- After a full-mask warp barrier, the warp may read everything its own lanes landed. -/
theorem full_syncWarp_no_false_positive (c : Cta) (wid reader a : Nat)
    (hreader : reader / 32 = wid) (landed : c.inflightAt a = false)
    (own : ∀ r ∈ c.records, r.addr = a → r.writer / 32 = wid) :
    (c.step (.syncWarp wid allLanes)).checkSmemRead reader a = false := by exact check_of_parts _ reader a landed (full_syncWarp_recordHazard c wid reader a hreader own)

/-- The masks do not compose. Lane 2 is ordered after lane 0 through lane 1, and the
detector still reports it. Overlapping partial barriers can raise a false alarm. -/
theorem partial_masks_are_conservative :
    ((Cta.init 32).run [.issue 0 7, .commit 0, .wait 0 0,
      .syncWarp 0 3, .syncWarp 0 6]).checkSmemRead 2 7 = true := by rfl

/-! ## Checked execution

`Cta.step` accepts every operation. The simulator does not: it throws on a hazardous copy and
on a wait count above seven. `Cta.stepChecked` returns `none` in these cases. -/

namespace Cta

/-- `check_smem_write`: `true` if a copy into `a` is in flight anywhere in the CTA, or if
`writer` may not see a landed copy to `a` yet. -/
def checkSmemWrite (c : Cta) (writer a : Nat) : Bool :=
  c.inflightAt a || c.recordHazard writer a

/-- The counts that `cp_async_wait_group` accepts since v0.2.1. A `Nat` is never negative. -/
def validWaitCount (n : Nat) : Bool := decide (n ≤ 7)

/-- One operation as the simulator runs it. `none` stands for an exception. -/
def stepChecked (c : Cta) : Op → Option Cta
  | .issue t a => if t < c.count && !c.checkSmemWrite t a then some (c.step (.issue t a)) else none
  | .commit t => if t < c.count then some (c.step (.commit t)) else none
  | .wait t n => if t < c.count && validWaitCount n then some (c.step (.wait t n)) else none
  | .syncWarp wid mask => some (c.step (.syncWarp wid mask))
  | .syncThreads => some (c.step .syncThreads)

/-- The first rejected operation ends the run. -/
def runChecked : Cta → List Op → Option Cta
  | c, [] => some c
  | c, op :: ops =>
      match c.stepChecked op with
      | some c' => runChecked c' ops
      | none => none

end Cta

theorem stepChecked_eq_step (c c' : Cta) (op : Op) (h : c.stepChecked op = some c') :
    c' = c.step op := by
      simp only [Cta.step, Cta.stepChecked] at *
      grind (splits := 4) (ematch := 3)

theorem runChecked_cons (c c' : Cta) (op : Op) (ops : List Op) (h : c.stepChecked op = some c') :
    c.runChecked (op :: ops) = c'.runChecked ops := by simp [Cta.runChecked, h]

theorem runChecked_cons_none (c : Cta) (op : Op) (ops : List Op) (h : c.stepChecked op = none) :
    c.runChecked (op :: ops) = none := by simp [Cta.runChecked, h]

/-- An accepted run ends in the same state as the unchecked one. -/
theorem runChecked_eq_run (ops : List Op) (c c' : Cta) (h : c.runChecked ops = some c') :
    c' = c.run ops := by
      fun_induction Cta.runChecked c ops <;> simp_all [Cta.run]
      rename_i c op ops c'1 h1 h_1
      have h_inst := stepChecked_eq_step c c'1 op h1
      simp only [h_inst]

/-- A copy into an address that already has one in flight is rejected, whoever issues it. -/
theorem inflight_issue_rejected (c : Cta) (t u a : Nat) (ht : t < c.count)
    (ha : a ∈ (c.queue t).inflight) : c.stepChecked (.issue u a) = none := by
      simp [Cta.stepChecked]
      simp [Cta.checkSmemWrite]
      grind [Cta.inflightAt]

theorem issue_accepted (c : Cta) (t a : Nat) (ht : t < c.count)
    (clear : c.checkSmemWrite t a = false) :
    c.stepChecked (.issue t a) = some (c.step (.issue t a)) := by
      cases c
      simp only [Cta.stepChecked, Cta.step, Cta.checkSmemWrite] at *
      grind

theorem issue_blocked (c : Cta) (t a : Nat) (hazard : c.checkSmemWrite t a = true) :
    c.stepChecked (.issue t a) = none := by simp [Cta.stepChecked, hazard]

theorem commit_accepted (c : Cta) (t : Nat) (ht : t < c.count) :
    c.stepChecked (.commit t) = some (c.step (.commit t)) := by
      cases c
      simp only [Cta.stepChecked] at *
      grind

/-- A writer and a single reader face the same test, as in the simulator. -/
theorem checkSmemWrite_eq_read (c : Cta) (t a : Nat) :
    c.checkSmemWrite t a = c.checkSmemRead t a := by simp [Cta.checkSmemWrite, Cta.checkSmemRead]

theorem init_write_clear (count t a : Nat) : (Cta.init count).checkSmemWrite t a = false := by
  (
    unfold PtxSim.Formal.Pipeline.Cta.checkSmemWrite PtxSim.Formal.Pipeline.Cta.init
    unfold PtxSim.Formal.Pipeline.Cta.inflightAt PtxSim.Formal.Pipeline.AsyncState.empty PtxSim.Formal.Pipeline.Cta.recordHazard
    unfold PtxSim.Formal.Pipeline.AsyncState.inflight PtxSim.Formal.Pipeline.RetiredCopy.visibleTo
    simp
  )

theorem issue_in_flight (c : Cta) (t a : Nat) :
    a ∈ ((c.step (.issue t a)).queue t).inflight := by
      cases c
      simp only [AsyncState.inflight, Cta.step, Cta.setQueue, AsyncState.issue] at *
      grind

/-- The state after thread `t` has committed one copy into `a`. -/
def issuedCta (count t a : Nat) : Cta :=
  ((Cta.init count).step (.issue t a)).step (.commit t)

/-- The same state once `t` has waited for the copy. -/
def landedCta (count t a : Nat) : Cta := (issuedCta count t a).step (.wait t 0)

theorem issue_commit_queue (c : Cta) (t a u : Nat) :
    ((c.step (.issue t a)).step (.commit t)).queue u = if u = t then
      ⟨(c.queue t).committed ++ [(c.queue t).current ++ [a]], [], (c.queue t).retired⟩
    else c.queue u := by
      cases c
      simp only [Cta.step, Cta.setQueue, AsyncState.issue, AsyncState.commitGroup] at *
      grind

theorem issued_queue_self (count t a : Nat) :
    (issuedCta count t a).queue t = ⟨[[a]], [], []⟩ := by
      simp [PtxSim.Formal.Pipeline.issuedCta, PtxSim.Formal.Pipeline.issue_commit_queue]
      refine ⟨?_, ?_⟩
      · first | assumption | rfl | contradiction
      · first | assumption | rfl | contradiction

theorem issue_commit_other (c : Cta) (t a u : Nat) (ne : u ≠ t) :
    ((c.step (.issue t a)).step (.commit t)).queue u = c.queue u := by
      rw [issue_commit_queue]
      grind (splits := 4) (ematch := 3)

theorem init_queue_empty (count u : Nat) : (Cta.init count).queue u = AsyncState.empty := by rfl

theorem issued_queue_other (count t a u : Nat) (ne : u ≠ t) :
    (issuedCta count t a).queue u = AsyncState.empty := by exact issue_commit_other _ t a u ne

theorem issued_rest (count t a : Nat) :
    (issuedCta count t a).count = count ∧ (issuedCta count t a).records = [] := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem landing_zero (c : Cta) (t : Nat) :
    c.landing t 0 = (c.queue t).committed.flatten := by simp [Cta.landing]

theorem issued_landing (count t a : Nat) : (issuedCta count t a).landing t 0 = [a] := by
  rw [landing_zero]
  simp [issued_queue_self]

theorem wait_zero_queue_self (c : Cta) (t : Nat) : (c.step (.wait t 0)).queue t =
    ⟨[], (c.queue t).current, (c.queue t).retired ++ (c.queue t).committed.flatten⟩ := by
      simp only [Cta.step, Cta.setQueue] at *
      grind [AsyncState.waitGroup]

theorem wait_queue_other (c : Cta) (t u n : Nat) (ne : u ≠ t) :
    (c.step (.wait t n)).queue u = c.queue u := by
      cases c
      simp only [Cta.step, Cta.setQueue] at *
      grind

theorem landed_queue_self (count t a : Nat) :
    (landedCta count t a).queue t = ⟨[], [], [a]⟩ := by simp [landedCta, issued_queue_self, wait_zero_queue_self]

theorem landed_queue_other (count t a u : Nat) (ne : u ≠ t) :
    (landedCta count t a).queue u = AsyncState.empty := by grind [landedCta, issued_queue_other, wait_queue_other]

theorem fresh_append (t a : Nat) (rs : List RetiredCopy) (as : List Nat) (h1 : rs = [])
    (h2 : as = [a]) : rs ++ as.map (RetiredCopy.fresh t) = [RetiredCopy.fresh t a] := by
      subst h1
      subst h2
      rfl

theorem landed_records (count t a : Nat) :
    (landedCta count t a).records = [RetiredCopy.fresh t a] := by exact fresh_append t a _ _ (issued_rest count t a).2 (issued_landing count t a)

theorem landed_queue (count t a u : Nat) : (landedCta count t a).queue u =
    if u = t then ⟨[], [], [a]⟩ else AsyncState.empty := by grind [PtxSim.Formal.Pipeline.landedCta, PtxSim.Formal.Pipeline.AsyncState.empty, PtxSim.Formal.Pipeline.issued_queue_self, PtxSim.Formal.Pipeline.issue_commit_queue, PtxSim.Formal.Pipeline.landed_queue_self, PtxSim.Formal.Pipeline.landed_queue_other, PtxSim.Formal.Pipeline.wait_zero_queue_self, PtxSim.Formal.Pipeline.issued_queue_other, PtxSim.Formal.Pipeline.issued_landing, PtxSim.Formal.Pipeline.init_queue_empty]

theorem landed_no_inflight (count t a u : Nat) :
    ((landedCta count t a).queue u).inflight = [] := by grind [AsyncState.inflight, AsyncState.empty, landed_queue]

theorem landed_inflight (count t a b : Nat) :
    (landedCta count t a).inflightAt b = false := by
      rw [inflightAt_false_iff]
      have := @landed_no_inflight
      grind (splits := 4) (ematch := 3)

theorem runChecked_three (c c1 c2 c3 : Cta) (o1 o2 o3 : Op) (ops : List Op)
    (h1 : c.stepChecked o1 = some c1) (h2 : c1.stepChecked o2 = some c2)
    (h3 : c2.stepChecked o3 = some c3) :
    c.runChecked (o1 :: o2 :: o3 :: ops) = c3.runChecked ops := by simp [Cta.runChecked, h1, h2, h3]

theorem init_issue_accepted (count t a : Nat) (ht : t < count) :
    (Cta.init count).stepChecked (.issue t a) =
      some ((Cta.init count).step (.issue t a)) := by exact issue_accepted _ t a ht (init_write_clear count t a)

theorem init_commit_accepted (count t a : Nat) (ht : t < count) :
    ((Cta.init count).step (.issue t a)).stepChecked (.commit t) =
      some (issuedCta count t a) := by exact commit_accepted _ t ht

theorem wait_accepted (c : Cta) (t n : Nat) (hn : n ≤ 7) (ht : t < c.count) :
    c.stepChecked (.wait t n) = some (c.step (.wait t n)) := by
      simp [Cta.stepChecked, Cta.step]
      refine ⟨?_, ?_⟩
      · assumption
      · simp_all [Cta.validWaitCount]

theorem wait_rejected (c : Cta) (t n : Nat) (hn : 7 < n) :
    c.stepChecked (.wait t n) = none := by
      (
        unfold PtxSim.Formal.Pipeline.Cta.stepChecked
        unfold PtxSim.Formal.Pipeline.Cta.checkSmemWrite PtxSim.Formal.Pipeline.Cta.step PtxSim.Formal.Pipeline.Cta.validWaitCount
        grind
      )

theorem wait_zero_accepted (c : Cta) (t : Nat) (ht : t < c.count) :
    c.stepChecked (.wait t 0) = some (c.step (.wait t 0)) := by
      (
        cases c
        simp only [PtxSim.Formal.Pipeline.Cta.stepChecked, PtxSim.Formal.Pipeline.Cta.validWaitCount] at *
        grind
      )

theorem issued_wait_accepted (count t a : Nat) (ht : t < count) :
    (issuedCta count t a).stepChecked (.wait t 0) = some (landedCta count t a) := by exact wait_zero_accepted _ t ht

theorem land_run (count t a : Nat) (ht : t < count) (ops : List Op) :
    (Cta.init count).runChecked (.issue t a :: .commit t :: .wait t 0 :: ops) =
      (landedCta count t a).runChecked ops := by exact runChecked_three _ _ _ _ _ _ _ ops (init_issue_accepted count t a ht) (init_commit_accepted count t a ht) (issued_wait_accepted count t a ht)

theorem fresh_visible_iff (t u a : Nat) :
    (RetiredCopy.fresh t a).visibleTo u = true ↔ t = u := by
      (
        constructor
        · intro a1
          grind [PtxSim.Formal.Pipeline.RetiredCopy.visibleTo, PtxSim.Formal.Pipeline.RetiredCopy.fresh]
        · intro a1
          subst a1
          simp_all [PtxSim.Formal.Pipeline.RetiredCopy.visibleTo, PtxSim.Formal.Pipeline.RetiredCopy.fresh]
      )

theorem fresh_record_hazard (c : Cta) (t u a : Nat) (h : c.records = [RetiredCopy.fresh t a]) :
    c.recordHazard u a = !(RetiredCopy.fresh t a).visibleTo u := by simp_all [Cta.recordHazard, RetiredCopy.fresh]

theorem landed_recordHazard (count t u a : Nat) :
    (landedCta count t a).recordHazard u a = !(RetiredCopy.fresh t a).visibleTo u := by exact fresh_record_hazard _ t u a (landed_records count t a)

theorem write_of_quiet (c : Cta) (u a : Nat) (h : c.inflightAt a = false) :
    c.checkSmemWrite u a = c.recordHazard u a := by simp [Cta.checkSmemWrite, h]

theorem landed_write (count t u a : Nat) :
    (landedCta count t a).checkSmemWrite u a = !(RetiredCopy.fresh t a).visibleTo u := by simp only [write_of_quiet, landed_inflight, landed_recordHazard]

/-- Before any barrier, a landed copy blocks every thread except its writer. -/
theorem landed_write_iff (count t u a : Nat) :
    (landedCta count t a).checkSmemWrite u a = false ↔ t = u := by
      constructor
      · have := @landed_write
        have := @fresh_visible_iff
        grind (splits := 4) (ematch := 3)
      · intro h
        subst h
        rw [landed_write]
        simp [fresh_visible_iff]

theorem barrier_write (c : Cta) (u a : Nat) (h : c.inflightAt a = false) :
    (c.step .syncThreads).checkSmemWrite u a = false := by exact check_of_parts _ u a h (barrier_recordHazard c u a)

theorem landed_barrier_clear (count t u a b : Nat) :
    ((landedCta count t a).step .syncThreads).checkSmemWrite u b = false := by exact barrier_write _ u b (landed_inflight count t a b)

theorem runChecked_single (c c' : Cta) (op : Op) (h : c.stepChecked op = some c') :
    c.runChecked [op] = some c' := by exact runChecked_cons c c' op _ h

theorem runChecked_second_none (c c1 : Cta) (o1 o2 : Op) (h1 : c.stepChecked o1 = some c1)
    (h2 : c1.stepChecked o2 = none) : c.runChecked [o1, o2] = none := by simp [Cta.runChecked, h1, h2]

theorem land_then_none (count t a : Nat) (op : Op) (ht : t < count)
    (h : (landedCta count t a).stepChecked op = none) :
    (Cta.init count).runChecked [.issue t a, .commit t, .wait t 0, op] = none := by
      rw [land_run]
      · apply runChecked_cons_none <;> assumption
      · exact of_eq_true (eq_true ht)

theorem land_then_some (count t a : Nat) (op : Op) (c : Cta) (ht : t < count)
    (h : (landedCta count t a).stepChecked op = some c) :
    (Cta.init count).runChecked [.issue t a, .commit t, .wait t 0, op] = some c := by
      rw [PtxSim.Formal.Pipeline.land_run]
      · apply PtxSim.Formal.Pipeline.runChecked_single <;> assumption
      · exact of_eq_true (eq_true ht)

theorem runChecked_barrier (c c' : Cta) (op : Op)
    (h : (c.step .syncThreads).stepChecked op = some c') :
    c.runChecked [.syncThreads, op] = some c' := by exact runChecked_single _ c' op h

theorem land_barrier_then (count t a : Nat) (op : Op) (c : Cta) (ht : t < count)
    (h : ((landedCta count t a).step .syncThreads).stepChecked op = some c) :
    (Cta.init count).runChecked [.issue t a, .commit t, .wait t 0, .syncThreads, op] =
      some c := by
        rw [PtxSim.Formal.Pipeline.land_run]
        · apply PtxSim.Formal.Pipeline.runChecked_barrier <;> assumption
        · exact of_eq_true (eq_true ht)

theorem fresh_hidden (t u a : Nat) (ne : t ≠ u) :
    (RetiredCopy.fresh t a).visibleTo u = false := by
      have := @PtxSim.Formal.Pipeline.fresh_visible_iff
      simp only [PtxSim.Formal.Pipeline.RetiredCopy.visibleTo, PtxSim.Formal.Pipeline.RetiredCopy.fresh] at *
      have hc0 := this t u a
      grind

theorem landed_write_blocked (count t u a : Nat) (ne : t ≠ u) :
    (landedCta count t a).checkSmemWrite u a = true := by
      rw [landed_write]
      rw [fresh_hidden]
      · simp
      · intro h
        subst h
        exact ne (Eq.refl t)

theorem landed_issue_blocked (count t u a : Nat) (ne : t ≠ u) :
    (landedCta count t a).stepChecked (.issue u a) = none := by exact issue_blocked _ u a (landed_write_blocked count t u a ne)

theorem landed_self_issue (count t a : Nat) (ht : t < count) :
    (landedCta count t a).stepChecked (.issue t a) =
      some ((landedCta count t a).step (.issue t a)) := by exact issue_accepted _ t a ht ((landed_write_iff count t t a).2 rfl)

theorem landed_barrier_issue (count t u a : Nat) (hu : u < count) :
    ((landedCta count t a).step .syncThreads).stepChecked (.issue u a) =
      some (((landedCta count t a).step .syncThreads).step (.issue u a)) := by exact issue_accepted _ u a hu (landed_barrier_clear count t u a a)

theorem isSome_of_eq (o : Option Cta) (c : Cta) (h : o = some c) : o.isSome = true := by
  subst h
  rfl

theorem duplicate_after_issue (count t u a : Nat) (ht : t < count) :
    ((Cta.init count).step (.issue t a)).stepChecked (.issue u a) = none := by exact inflight_issue_rejected _ t u a ht (issue_in_flight _ t a)

/-- Two copies into one address without a wait: "overlapping in-flight cp.async". -/
theorem duplicate_issue_rejected (count t u a : Nat) (ht : t < count) :
    (Cta.init count).runChecked [.issue t a, .issue u a] = none := by exact runChecked_second_none _ _ _ _ (init_issue_accepted count t a ht) (duplicate_after_issue count t u a ht)

/-- The same for any two threads: without a barrier only the writer may overwrite its copy. -/
theorem unsynced_overwrite_rejected_any (count t u a : Nat) (ht : t < count) (ne : t ≠ u) :
    (Cta.init count).runChecked [.issue t a, .commit t, .wait t 0, .issue u a] = none := by exact land_then_none count t a _ ht (landed_issue_blocked count t u a ne)

/-- Thread 1 overwrites the landed copy of thread 0 without a barrier:
"unsynchronized cp.async overwrite". -/
theorem unsynced_overwrite_rejected (count a : Nat) (h : 2 ≤ count) :
    (Cta.init count).runChecked [.issue 0 a, .commit 0, .wait 0 0, .issue 1 a] = none := by
      apply unsynced_overwrite_rejected_any
      · omega
      · intro h1
        contradiction

/-- A thread may overwrite its own landed copy without a barrier. -/
theorem self_overwrite_accepted (count a : Nat) (h : 0 < count) :
    ((Cta.init count).runChecked
      [.issue 0 a, .commit 0, .wait 0 0, .issue 0 a]).isSome = true := by exact isSome_of_eq ((Cta.init count).runChecked [Op.issue 0 a, Op.commit 0, Op.wait 0 0, Op.issue 0 a]) ((landedCta count 0 a).step (Op.issue 0 a)) (land_then_some count 0 a (Op.issue 0 a) ((landedCta count 0 a).step (Op.issue 0 a)) h (landed_self_issue count 0 a h))

theorem barrier_overwrite_runs (count t u a : Nat) (ht : t < count) (hu : u < count) :
    (Cta.init count).runChecked [.issue t a, .commit t, .wait t 0, .syncThreads, .issue u a] =
      some (((landedCta count t a).step .syncThreads).step (.issue u a)) := by exact land_barrier_then count t a _ _ ht (landed_barrier_issue count t u a hu)

/-- The same for any two threads. -/
theorem cta_barrier_overwrite_accepted_any (count t u a : Nat) (ht : t < count)
    (hu : u < count) : ((Cta.init count).runChecked
      [.issue t a, .commit t, .wait t 0, .syncThreads, .issue u a]).isSome = true := by exact isSome_of_eq _ _ (barrier_overwrite_runs count t u a ht hu)

/-- After a CTA barrier, another thread may overwrite the landed copy. -/
theorem cta_barrier_overwrite_accepted (count a : Nat) (h : 2 ≤ count) :
    ((Cta.init count).runChecked
      [.issue 0 a, .commit 0, .wait 0 0, .syncThreads, .issue 1 a]).isSome = true := by exact cta_barrier_overwrite_accepted_any count _ _ a (by omega) (by omega)

/-- A wait count above seven is rejected. Up to seven, the checked step is the plain one. -/
theorem wait_above_seven_rejected (c : Cta) (t n : Nat) :
    (7 < n → c.stepChecked (.wait t n) = none) ∧
    (n ≤ 7 → t < c.count → c.stepChecked (.wait t n) = some (c.step (.wait t n))) := by exact ⟨wait_rejected c t n, wait_accepted c t n⟩

/-! ## The double-buffered pipeline -/

inductive Phase where
  | start | fetch | wait | ready | load | consumed | done
  deriving DecidableEq

/-- `tile` is the current iteration. Only CTA barriers advance it. -/
structure PipeState where
  phase : Nat → Phase
  tile : Nat
  cta : Cta

/-- Thread `t` copies its part of tile `k` into stage `k % 2`. -/
def cell (t k : Nat) : Nat := 2 * t + k % 2

def setPhase (f : Nat → Phase) (t : Nat) (p : Phase) : Nat → Phase :=
  fun u => if u = t then p else f u

/-- cp.async and commit_group for tile `k`. -/
def prefetch (c : Cta) (t k : Nat) : Cta := c.run [.issue t (cell t k), .commit t]

/-- One step of a CTA with `count` threads that consumes `tiles` tiles. Without any tile the
threads skip the loop and copy nothing. -/
inductive Step (count tiles : Nat) : PipeState → PipeState → Prop where
  | prefetchFirst (s : PipeState) (t : Nat) (ht : t < count) (hp : s.phase t = .start)
      (pos : 0 < tiles) :
      Step count tiles s ⟨setPhase s.phase t .fetch, s.tile, prefetch s.cta t s.tile⟩
  | prefetchNext (s : PipeState) (t : Nat) (ht : t < count) (hp : s.phase t = .fetch)
      (more : s.tile + 1 < tiles) :
      Step count tiles s ⟨setPhase s.phase t .wait, s.tile, prefetch s.cta t (s.tile + 1)⟩
  | noMoreTiles (s : PipeState) (t : Nat) (ht : t < count) (hp : s.phase t = .fetch)
      (last : ¬ s.tile + 1 < tiles) :
      Step count tiles s ⟨setPhase s.phase t .wait, s.tile, s.cta⟩
  | waitCurrent (s : PipeState) (t : Nat) (ht : t < count) (hp : s.phase t = .wait) :
      Step count tiles s ⟨setPhase s.phase t .ready, s.tile,
        s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))⟩
  | barrierReady (s : PipeState) (all : ∀ t, t < count → s.phase t = .ready) :
      Step count tiles s ⟨fun _ => .load, s.tile, s.cta.step .syncThreads⟩
  | consumeLdmatrix (s : PipeState) (t : Nat) (ht : t < count) (hp : s.phase t = .load) :
      Step count tiles s ⟨setPhase s.phase t .consumed, s.tile, s.cta⟩
  | barrierConsumed (s : PipeState) (all : ∀ t, t < count → s.phase t = .consumed)
      (more : s.tile + 1 < tiles) :
      Step count tiles s ⟨fun _ => .fetch, s.tile + 1, s.cta.step .syncThreads⟩
  | finish (s : PipeState) (all : ∀ t, t < count → s.phase t = .consumed)
      (last : ¬ s.tile + 1 < tiles) :
      Step count tiles s ⟨fun _ => .done, s.tile, s.cta.step .syncThreads⟩
  | finishEmpty (s : PipeState) (empty : tiles = 0)
      (all : ∀ t, t < count → s.phase t = .start) :
      Step count tiles s ⟨fun _ => .done, s.tile, s.cta⟩

inductive Reachable (count tiles : Nat) : PipeState → Prop where
  | init : Reachable count tiles ⟨fun _ => .start, 0, Cta.init count⟩
  | step (s s' : PipeState) (hs : Reachable count tiles s) (h : Step count tiles s s') :
      Reachable count tiles s'

/-- Reads: no alarm on any part of the current stage, and every thread has landed exactly
the tiles up to the current one. Prefetches: nobody still reads the target stage, no
copy into it is in flight, and no landed copy in it awaits a barrier. -/
def Safe (count tiles : Nat) (s : PipeState) : Prop :=
  (∀ reader, reader < count → s.phase reader = .load → ∀ writer, writer < count →
    s.cta.checkSmemRead reader (cell writer s.tile) = false ∧
    (s.cta.queue writer).retired = (List.range (s.tile + 1)).map (cell writer)) ∧
  (∀ t, t < count → s.phase t = .fetch → s.tile + 1 < tiles →
    (∀ u, u < count → s.phase u ≠ .load) ∧
    ∀ reader, s.cta.checkSmemRead reader (cell t (s.tile + 1)) = false)

/-- Groups that thread `t` has in flight in each phase. -/
def expectedGroups (tiles t k : Nat) : Phase → List (List Nat)
  | .start => []
  | .fetch => [[cell t k]]
  | .wait => if k + 1 < tiles then [[cell t k], [cell t (k + 1)]] else [[cell t k]]
  | .done => []
  | _ => if k + 1 < tiles then [[cell t (k + 1)]] else []

/-- Number of tiles that thread `t` has landed in each phase. -/
def landedTiles (k : Nat) : Phase → Nat
  | .start | .fetch | .wait => k
  | _ => k + 1

def beforeRead (p : Phase) : Prop := p = .start ∨ p = .fetch ∨ p = .wait ∨ p = .ready
def afterRead (p : Phase) : Prop := p = .load ∨ p = .consumed

structure Inv (count tiles : Nat) (s : PipeState) : Prop where
  size : s.cta.count = count
  side : (∀ t, t < count → beforeRead (s.phase t)) ∨ (∀ t, t < count → afterRead (s.phase t)) ∨
    (∀ t, t < count → s.phase t = .done)
  first : ∀ t, t < count → s.phase t = .start → s.tile = 0
  groups : ∀ t, t < count →
    (s.cta.queue t).committed = expectedGroups tiles t s.tile (s.phase t)
  closed : ∀ t, t < count → (s.cta.queue t).current = []
  log : ∀ t, t < count →
    (s.cta.queue t).retired = (List.range (landedTiles s.tile (s.phase t))).map (cell t)
  recorded : ∀ r ∈ s.cta.records,
    r.writer < count ∧ s.phase r.writer = .ready ∧ r.addr = cell r.writer s.tile

theorem prefetch_queue (c : Cta) (t k u : Nat) :
    (prefetch c t k).queue u = if u = t then
      ⟨(c.queue t).committed ++ [(c.queue t).current ++ [cell t k]], [], (c.queue t).retired⟩
    else c.queue u := by simp_all [prefetch, Cta.run, Cta.step, Cta.setQueue, AsyncState.issue, AsyncState.commitGroup]

theorem prefetch_rest (c : Cta) (t k : Nat) :
    (prefetch c t k).count = c.count ∧ (prefetch c t k).records = c.records := by
      refine ⟨?_, ?_⟩
      · first | assumption | rfl | contradiction
      · first | assumption | rfl | contradiction

theorem not_both_sides (p : Phase) : ¬ (beforeRead p ∧ afterRead p) := by grind [beforeRead, afterRead, afterRead, beforeRead]

theorem side_update (f : Nat → Phase) (count t : Nat) (p : Phase) (ht : t < count)
    (h : (∀ u, u < count → beforeRead (f u)) ∨ (∀ u, u < count → afterRead (f u)) ∨
      (∀ u, u < count → f u = .done))
    (same : (beforeRead (f t) ∧ beforeRead p) ∨ (afterRead (f t) ∧ afterRead p)) :
    (∀ u, u < count → beforeRead (setPhase f t p u)) ∨
    (∀ u, u < count → afterRead (setPhase f t p u)) ∨
    (∀ u, u < count → setPhase f t p u = .done) := by grind [beforeRead, afterRead, not_both_sides, setPhase]

theorem thread_first (f : Nat → Phase) (count tile t : Nat) (p : Phase)
    (h : ∀ u, u < count → f u = .start → tile = 0) (notStart : p ≠ .start) :
    ∀ u, u < count → setPhase f t p u = .start → tile = 0 := by
      intro u
      intro h1
      intro h2
      grind [beforeRead, afterRead, not_both_sides, setPhase]

theorem thread_groups (f : Nat → Phase) (count tiles tile t : Nat) (p : Phase)
    (q q' : Nat → AsyncState) (others : ∀ u, u ≠ t → q' u = q u)
    (h : ∀ u, u < count → (q u).committed = expectedGroups tiles u tile (f u))
    (mine : (q' t).committed = expectedGroups tiles t tile p) :
    ∀ u, u < count → (q' u).committed = expectedGroups tiles u tile (setPhase f t p u) := by
      intro u
      rw [setPhase]
      grind (splits := 4) (ematch := 3)

theorem thread_closed (count t : Nat) (q q' : Nat → AsyncState)
    (others : ∀ u, u ≠ t → q' u = q u) (h : ∀ u, u < count → (q u).current = [])
    (mine : (q' t).current = []) : ∀ u, u < count → (q' u).current = [] := by grind (splits := 4) (ematch := 3)

theorem thread_log (f : Nat → Phase) (count tile t : Nat) (p : Phase)
    (q q' : Nat → AsyncState) (others : ∀ u, u ≠ t → q' u = q u)
    (h : ∀ u, u < count →
      (q u).retired = (List.range (landedTiles tile (f u))).map (cell u))
    (mine : (q' t).retired = (List.range (landedTiles tile p)).map (cell t)) :
    ∀ u, u < count →
      (q' u).retired = (List.range (landedTiles tile (setPhase f t p u))).map (cell u) := by
        intro u
        (
          rw [setPhase]
          grind (splits := 4) (ematch := 3)
        )

theorem thread_recorded (f : Nat → Phase) (count tile t : Nat) (p : Phase) (ht : t < count)
    (rs rs' : List RetiredCopy)
    (h : ∀ r ∈ rs, r.writer < count ∧ f r.writer = .ready ∧ r.addr = cell r.writer tile)
    (new : ∀ r ∈ rs', (r ∈ rs ∧ r.writer ≠ t) ∨
      (r.writer = t ∧ p = .ready ∧ r.addr = cell t tile)) :
    ∀ r ∈ rs', r.writer < count ∧ setPhase f t p r.writer = .ready ∧
      r.addr = cell r.writer tile := by
        intro r
        intro h1
        refine ⟨?_, ?_⟩
        · grind (splits := 4) (ematch := 3)
        · refine ⟨?_, ?_⟩
          · rw [setPhase]
            grind (splits := 4) (ematch := 3)
          · grind (splits := 4) (ematch := 3)

theorem inv_of_fields (count tiles tile : Nat) (f : Nat → Phase) (c : Cta)
    (h : c.count = count ∧
      ((∀ t, t < count → beforeRead (f t)) ∨ (∀ t, t < count → afterRead (f t)) ∨
        (∀ t, t < count → f t = .done)) ∧
      (∀ t, t < count → f t = .start → tile = 0) ∧
      (∀ t, t < count → (c.queue t).committed = expectedGroups tiles t tile (f t)) ∧
      (∀ t, t < count → (c.queue t).current = []) ∧
      (∀ t, t < count →
        (c.queue t).retired = (List.range (landedTiles tile (f t))).map (cell t)) ∧
      (∀ r ∈ c.records,
        r.writer < count ∧ f r.writer = .ready ∧ r.addr = cell r.writer tile)) : Inv count tiles ⟨f, tile, c⟩ := by first | grind [beforeRead, afterRead, expectedGroups, cell, landedTiles, Inv, cases Inv] | solve_by_elim (maxDepth := 8) [Inv.mk]

theorem init_side (count : Nat) :
    (∀ t, t < count → beforeRead ((fun _ : Nat => Phase.start) t)) ∨
    (∀ t, t < count → afterRead ((fun _ : Nat => Phase.start) t)) ∨
      (∀ t, t < count → (fun _ : Nat => Phase.start) t = .done) := by simp [beforeRead]

theorem inv_init (count tiles : Nat) :
    Inv count tiles ⟨fun _ => .start, 0, Cta.init count⟩ := by
      constructor
      · rfl
      · apply init_side
      · intro t
        intro h
        intro h1
        simp only
      · intro t
        intro h
        rfl
      · intro t
        intro h
        rfl
      · intro t
        intro h
        rfl
      · intro r
        intro h
        refine ⟨?_, ?_⟩
        · contradiction
        · refine ⟨?_, ?_⟩
          · contradiction
          · contradiction

theorem step_side (count tiles : Nat) (s : PipeState) (t : Nat) (p : Phase)
    (hs : Inv count tiles s) (ht : t < count)
    (same : (beforeRead (s.phase t) ∧ beforeRead p) ∨ (afterRead (s.phase t) ∧ afterRead p)) :
    (∀ u, u < count → beforeRead (setPhase s.phase t p u)) ∨
    (∀ u, u < count → afterRead (setPhase s.phase t p u)) ∨
    (∀ u, u < count → setPhase s.phase t p u = .done) := by exact side_update _ count t p ht hs.side same

theorem step_first (count tiles : Nat) (s : PipeState) (t : Nat) (p : Phase)
    (hs : Inv count tiles s) (notStart : p ≠ .start) :
    ∀ u, u < count → setPhase s.phase t p u = .start → s.tile = 0 := by
      (
        intro u a a1
        exact thread_first _ count _ t p hs.first notStart u a a1
      )

theorem step_groups (count tiles : Nat) (s : PipeState) (t : Nat) (p : Phase) (c : Cta)
    (hs : Inv count tiles s) (others : ∀ u, u ≠ t → c.queue u = s.cta.queue u)
    (groups : (c.queue t).committed = expectedGroups tiles t s.tile p) :
    ∀ u, u < count →
      (c.queue u).committed = expectedGroups tiles u s.tile (setPhase s.phase t p u) := by
        (
          intro u a
          exact thread_groups _ count tiles _ t p _ _ others hs.groups groups u a
        )

theorem step_closed (count tiles : Nat) (s : PipeState) (t : Nat) (c : Cta)
    (hs : Inv count tiles s) (others : ∀ u, u ≠ t → c.queue u = s.cta.queue u)
    (closed : (c.queue t).current = []) : ∀ u, u < count → (c.queue u).current = [] := by
      (
        intro u a
        exact thread_closed count t _ _ others hs.closed closed u a
      )

theorem step_log (count tiles : Nat) (s : PipeState) (t : Nat) (p : Phase) (c : Cta)
    (hs : Inv count tiles s) (others : ∀ u, u ≠ t → c.queue u = s.cta.queue u)
    (log : (c.queue t).retired = (List.range (landedTiles s.tile p)).map (cell t)) :
    ∀ u, u < count → (c.queue u).retired =
      (List.range (landedTiles s.tile (setPhase s.phase t p u))).map (cell u) := by
        (
          intro u a
          exact thread_log _ count _ t p _ _ others hs.log log u a
        )

theorem step_recorded (count tiles : Nat) (s : PipeState) (t : Nat) (p : Phase) (c : Cta)
    (hs : Inv count tiles s) (ht : t < count)
    (recorded : ∀ r ∈ c.records, (r ∈ s.cta.records ∧ r.writer ≠ t) ∨
      (r.writer = t ∧ p = .ready ∧ r.addr = cell t s.tile)) :
    ∀ r ∈ c.records, r.writer < count ∧ setPhase s.phase t p r.writer = .ready ∧
      r.addr = cell r.writer s.tile := by
        (
          intro r a
          exact ⟨(thread_recorded _ count _ t p ht _ _ hs.recorded recorded r a).1, (thread_recorded _ count _ t p ht _ _ hs.recorded recorded r a).2.1, (thread_recorded _ count _ t p ht _ _ hs.recorded recorded r a).2.2⟩
        )

theorem step_recorded_writer (count tiles : Nat) (s : PipeState) (t : Nat) (p : Phase) (c : Cta)
    (hs : Inv count tiles s) (ht : t < count)
    (recorded : ∀ r ∈ c.records, (r ∈ s.cta.records ∧ r.writer ≠ t) ∨
      (r.writer = t ∧ p = .ready ∧ r.addr = cell t s.tile)) (r : RetiredCopy)
    (hr : r ∈ c.records) : r.writer < count := by exact (step_recorded count tiles s t p c hs ht recorded r hr).1

theorem step_recorded_phase (count tiles : Nat) (s : PipeState) (t : Nat) (p : Phase) (c : Cta)
    (hs : Inv count tiles s) (ht : t < count)
    (recorded : ∀ r ∈ c.records, (r ∈ s.cta.records ∧ r.writer ≠ t) ∨
      (r.writer = t ∧ p = .ready ∧ r.addr = cell t s.tile)) (r : RetiredCopy)
    (hr : r ∈ c.records) :
    setPhase s.phase t p r.writer = .ready := by exact (step_recorded count tiles s t p c hs ht recorded r hr).2.1

theorem step_recorded_addr (count tiles : Nat) (s : PipeState) (t : Nat) (p : Phase) (c : Cta)
    (hs : Inv count tiles s) (ht : t < count)
    (recorded : ∀ r ∈ c.records, (r ∈ s.cta.records ∧ r.writer ≠ t) ∨
      (r.writer = t ∧ p = .ready ∧ r.addr = cell t s.tile)) (r : RetiredCopy)
    (hr : r ∈ c.records) : r.addr = cell r.writer s.tile := by exact (step_recorded count tiles s t p c hs ht recorded r hr).2.2

/-- A step of one thread keeps the invariant if it leaves the other threads alone. -/
theorem inv_thread_step (count tiles : Nat) (s : PipeState) (t : Nat) (p : Phase) (c : Cta)
    (hs : Inv count tiles s) (ht : t < count)
    (same : (beforeRead (s.phase t) ∧ beforeRead p) ∨ (afterRead (s.phase t) ∧ afterRead p))
    (notStart : p ≠ .start) (size : c.count = s.cta.count)
    (others : ∀ u, u ≠ t → c.queue u = s.cta.queue u)
    (groups : (c.queue t).committed = expectedGroups tiles t s.tile p)
    (closed : (c.queue t).current = [])
    (log : (c.queue t).retired = (List.range (landedTiles s.tile p)).map (cell t))
    (recorded : ∀ r ∈ c.records, (r ∈ s.cta.records ∧ r.writer ≠ t) ∨
      (r.writer = t ∧ p = .ready ∧ r.addr = cell t s.tile)) :
    Inv count tiles ⟨setPhase s.phase t p, s.tile, c⟩ := by
      (
        have hs_1 := hs.first
        have hs_2 := hs.recorded
        have hs_3 := hs.side
        have hs_5 := hs.size
      )
      apply inv_of_fields
      refine ⟨?_, ?_⟩
      · subst hs_5
        exact size
      · refine ⟨?_, ?_⟩
        · apply step_side <;> assumption
        · refine ⟨?_, ?_⟩
          · apply step_first <;> assumption
          · refine ⟨?_, ?_⟩
            · apply step_groups <;> assumption
            · refine ⟨?_, ?_⟩
              · apply step_closed <;> assumption
              · refine ⟨?_, ?_⟩
                · apply step_log <;> assumption
                · intro r
                  intro h
                  refine ⟨?_, ?_⟩
                  · apply step_recorded_writer <;> assumption
                  · refine ⟨?_, ?_⟩
                    · subst hs_5
                      apply step_recorded_phase <;> assumption
                    · subst hs_5
                      apply step_recorded_addr <;> assumption

theorem inv_thread_step_of (count tiles : Nat) (s : PipeState) (t : Nat) (p : Phase) (c : Cta)
    (hs : Inv count tiles s) (ht : t < count)
    (h : ((beforeRead (s.phase t) ∧ beforeRead p) ∨ (afterRead (s.phase t) ∧ afterRead p)) ∧
  p ≠ .start ∧
  c.count = s.cta.count ∧
  (∀ u, u ≠ t → c.queue u = s.cta.queue u) ∧
  (c.queue t).committed = expectedGroups tiles t s.tile p ∧
  (c.queue t).current = [] ∧
  (c.queue t).retired = (List.range (landedTiles s.tile p)).map (cell t) ∧
  (∀ r ∈ c.records, (r ∈ s.cta.records ∧ r.writer ≠ t) ∨
    (r.writer = t ∧ p = .ready ∧ r.addr = cell t s.tile))) :
    Inv count tiles ⟨setPhase s.phase t p, s.tile, c⟩ := by
      obtain ⟨ha, hb⟩ := h
      obtain ⟨hba, hbb⟩ := hb
      obtain ⟨hbba, hbbb⟩ := hbb
      obtain ⟨hbbba, hbbbb⟩ := hbbb
      obtain ⟨hbbbba, hbbbbb⟩ := hbbbb
      obtain ⟨hbbbbba, hbbbbbb⟩ := hbbbbb
      obtain ⟨hbbbbbba, hbbbbbbb⟩ := hbbbbbb
      apply inv_thread_step <;> assumption

/-- A thread that is not at the ready barrier has no landed copy awaiting one. -/
theorem recorded_other (count tiles : Nat) (s : PipeState) (t : Nat) (hs : Inv count tiles s)
    (hp : s.phase t ≠ .ready) : ∀ r ∈ s.cta.records, r ∈ s.cta.records ∧ r.writer ≠ t := by
      intro r
      intro h
      refine ⟨?_, ?_⟩
      · exact of_eq_true (eq_true h)
      · have := @Inv.recorded
        grind (splits := 4) (ematch := 3)

theorem expected_before (tiles t k : Nat) :
    expectedGroups tiles t k .fetch = expectedGroups tiles t k .start ++ [[cell t k]] ∧
    (k + 1 < tiles → expectedGroups tiles t k .wait =
      expectedGroups tiles t k .fetch ++ [[cell t (k + 1)]]) ∧
    (¬ k + 1 < tiles → expectedGroups tiles t k .wait = expectedGroups tiles t k .fetch) := by simp [expectedGroups]

theorem expected_after (tiles t k : Nat) :
    expectedGroups tiles t k .load = expectedGroups tiles t k .ready ∧
    expectedGroups tiles t k .consumed = expectedGroups tiles t k .load ∧
    (k + 1 < tiles →
      expectedGroups tiles t (k + 1) .fetch = expectedGroups tiles t k .consumed) ∧
    (¬ k + 1 < tiles →
      expectedGroups tiles t k .done = expectedGroups tiles t k .consumed) := by simp [expectedGroups]

theorem barrier_cta (c : Cta) (t : Nat) : (c.step .syncThreads).count = c.count ∧
    (c.step .syncThreads).queue t = c.queue t ∧ (c.step .syncThreads).records = [] := by
      refine ⟨?_, ?_⟩
      · first | assumption | rfl | contradiction
      · refine ⟨?_, ?_⟩
        · first | assumption | rfl | contradiction
        · first | assumption | rfl | contradiction

theorem barrier_groups (count tiles k : Nat) (s : PipeState) (p q : Phase)
    (hs : Inv count tiles s) (all : ∀ t, t < count → s.phase t = q)
    (groups : ∀ t, expectedGroups tiles t k p = expectedGroups tiles t s.tile q) :
    ∀ t, t < count → ((s.cta.step .syncThreads).queue t).committed =
      expectedGroups tiles t k p := by
        intro t
        intro h
        have hs_3 := hs.groups
        simp only [barrier_cta]
        grind (splits := 4) (ematch := 3)

theorem barrier_closed (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) :
    ∀ t, t < count → ((s.cta.step .syncThreads).queue t).current = [] := by exact Inv.closed ‹_›

theorem barrier_log (count tiles k : Nat) (s : PipeState) (p q : Phase)
    (hs : Inv count tiles s) (all : ∀ t, t < count → s.phase t = q)
    (log : landedTiles k p = landedTiles s.tile q) :
    ∀ t, t < count → ((s.cta.step .syncThreads).queue t).retired =
      (List.range (landedTiles k p)).map (cell t) := by
        have hs_3 := hs.log
        simp only [barrier_cta]
        grind (splits := 4) (ematch := 3)

theorem barrier_size (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) :
    (s.cta.step .syncThreads).count = count := by exact hs.size

/-- A CTA barrier moves all threads to the same phase and clears the records. -/
theorem inv_barrier (count tiles k : Nat) (s : PipeState) (p q : Phase) (hs : Inv count tiles s)
    (all : ∀ t, t < count → s.phase t = q)
    (side : beforeRead p ∨ afterRead p ∨ p = .done) (notStart : p ≠ .start)
    (groups : ∀ t, expectedGroups tiles t k p = expectedGroups tiles t s.tile q)
    (log : landedTiles k p = landedTiles s.tile q) :
    Inv count tiles ⟨fun _ => p, k, s.cta.step .syncThreads⟩ := by
      have h_inst := barrier_size count tiles s hs
      apply inv_of_fields
      refine ⟨?_, ?_⟩
      · exact h_inst
      · refine ⟨?_, ?_⟩
        · grind (splits := 4) (ematch := 3)
        · refine ⟨?_, ?_⟩
          · intro t
            intro h
            intro h1
            subst h1
            exact False.elim (notStart (Eq.refl Phase.start))
          · refine ⟨?_, ?_⟩
            · apply barrier_groups <;> assumption
            · refine ⟨?_, ?_⟩
              · apply barrier_closed <;> assumption
              · refine ⟨?_, ?_⟩
                · apply barrier_log <;> assumption
                · intro r
                  intro h
                  refine ⟨?_, ?_⟩
                  · first | assumption | rfl | contradiction
                  · refine ⟨?_, ?_⟩
                    · first | assumption | rfl | contradiction
                    · first | assumption | rfl | contradiction

theorem queue_committed (count tiles : Nat) (s : PipeState) (t : Nat) (p : Phase)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = p) :
    (s.cta.queue t).committed = expectedGroups tiles t s.tile p := by
      subst hp
      apply Inv.groups <;> assumption

theorem queue_retired (count tiles : Nat) (s : PipeState) (t : Nat) (p : Phase)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = p) :
    (s.cta.queue t).retired = (List.range (landedTiles s.tile p)).map (cell t) := by
      subst hp
      apply Inv.log <;> assumption

theorem landed_values (k : Nat) :
    landedTiles k .start = k ∧ landedTiles k .fetch = k ∧ landedTiles k .wait = k ∧
    landedTiles k .ready = k + 1 ∧ landedTiles k .load = k + 1 ∧
    landedTiles k .consumed = k + 1 ∧ landedTiles k .done = k + 1 := by simp [landedTiles]

theorem noMoreTiles_queue (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .fetch)
    (last : ¬ s.tile + 1 < tiles) :
    (s.cta.queue t).committed = expectedGroups tiles t s.tile .wait ∧
    (s.cta.queue t).retired = (List.range (landedTiles s.tile .wait)).map (cell t) := by
      refine ⟨?_, ?_⟩
      · (have h_inst := PtxSim.Formal.Pipeline.queue_committed count tiles s t PtxSim.Formal.Pipeline.Phase.fetch hs ht hp; simp only [h_inst])
        have h_inst1 := PtxSim.Formal.Pipeline.barrier_closed count tiles s hs t ht
        have := @PtxSim.Formal.Pipeline.queue_committed
        simp only [PtxSim.Formal.Pipeline.expected_before]
        have := @PtxSim.Formal.Pipeline.queue_retired
        have h_inst2 := this count tiles s t PtxSim.Formal.Pipeline.Phase.fetch hs ht hp
        have := @PtxSim.Formal.Pipeline.expected_before
        grind (splits := 4) (ematch := 3)
      · have h_inst := PtxSim.Formal.Pipeline.queue_retired count tiles s t PtxSim.Formal.Pipeline.Phase.fetch hs ht hp
        first | assumption | rfl | contradiction

theorem consume_queue (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .load) :
    (s.cta.queue t).committed = expectedGroups tiles t s.tile .consumed ∧
    (s.cta.queue t).retired = (List.range (landedTiles s.tile .consumed)).map (cell t) := by
      refine ⟨?_, ?_⟩
      · (have h_inst := queue_committed count tiles s t Phase.load hs ht hp; simp only [h_inst])
        simp only [expected_after]
      · have h_inst := queue_retired count tiles s t Phase.load hs ht hp
        assumption

theorem prefetch_committed (c : Cta) (t k : Nat) (h : (c.queue t).current = []) :
    ((prefetch c t k).queue t).committed = (c.queue t).committed ++ [[cell t k]] := by
      rw [prefetch_queue]
      grind (splits := 4) (ematch := 3)

theorem prefetch_retired (c : Cta) (t k : Nat) :
    ((prefetch c t k).queue t).retired = (c.queue t).retired := by simp [prefetch_queue]

theorem prefetchFirst_queue (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .start) :
    ((prefetch s.cta t s.tile).queue t).committed = expectedGroups tiles t s.tile .fetch ∧
    ((prefetch s.cta t s.tile).queue t).retired =
      (List.range (landedTiles s.tile .fetch)).map (cell t) := by
        refine ⟨?_, ?_⟩
        · rw [prefetch_committed]
          · (have h_inst := queue_committed count tiles s t Phase.start hs ht hp; simp only [h_inst])
            simp only [expected_before]
          · apply Inv.closed <;> assumption
        · rw [prefetch_retired]
          have h_inst := queue_retired count tiles s t Phase.start hs ht hp
          assumption

theorem prefetchNext_committed (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .fetch) :
    ((prefetch s.cta t (s.tile + 1)).queue t).committed =
      expectedGroups tiles t s.tile .fetch ++ [[cell t (s.tile + 1)]] := by
        have hs_1 := hs.groups
        rw [prefetch_committed]
        · grind (splits := 4) (ematch := 3)
        · apply Inv.closed <;> assumption

theorem prefetchNext_retired (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .fetch) :
    ((prefetch s.cta t (s.tile + 1)).queue t).retired =
      (List.range (landedTiles s.tile .wait)).map (cell t) := by
        (
          have hs_1 := hs.log
          have hs_2 := hs.groups
          have hs_3 := hs.recorded
          have hs_4 := hs.first
          have hs_5 := hs.closed
          have hs_6 := fun r a => (hs.recorded r a).right.left
          have hs_7 := hs.side
          have hs_8 := fun r a => (hs.recorded r a).left
        )
        rw [PtxSim.Formal.Pipeline.prefetch_retired]
        have h_inst := hs_1 t ht
        have h_inst1 := hs_2 t ht
        have h_inst2 := hs_5 t ht
        have h_inst3 := PtxSim.Formal.Pipeline.queue_retired count tiles s t PtxSim.Formal.Pipeline.Phase.fetch hs ht hp
        first | assumption | rfl | contradiction

theorem expected_next (tiles t k : Nat) (more : k + 1 < tiles) :
    expectedGroups tiles t k .fetch ++ [[cell t (k + 1)]] = expectedGroups tiles t k .wait := by
      simp [expectedGroups]
      assumption

theorem prefetchNext_wait (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .fetch)
    (more : s.tile + 1 < tiles) :
    ((prefetch s.cta t (s.tile + 1)).queue t).committed = expectedGroups tiles t s.tile .wait := by
      (
        rw [PtxSim.Formal.Pipeline.prefetchNext_committed count tiles s t hs ht hp]
        exact PtxSim.Formal.Pipeline.expected_next tiles t _ more
      )

theorem prefetchNext_queue (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .fetch)
    (more : s.tile + 1 < tiles) :
    ((prefetch s.cta t (s.tile + 1)).queue t).committed = expectedGroups tiles t s.tile .wait ∧
    ((prefetch s.cta t (s.tile + 1)).queue t).retired =
      (List.range (landedTiles s.tile .wait)).map (cell t) := by exact ⟨prefetchNext_wait count tiles s t hs ht hp more, prefetchNext_retired count tiles s t hs ht hp⟩

theorem prefetch_facts (c : Cta) (t k : Nat) :
    (prefetch c t k).count = c.count ∧ ((prefetch c t k).queue t).current = [] ∧
    ∀ u, u ≠ t → (prefetch c t k).queue u = c.queue u := by
      refine ⟨?_, ?_⟩
      · simp only [prefetch_rest]
      · refine ⟨?_, ?_⟩
        · simp [prefetch_queue]
        · intro u
          rw [prefetch_queue]
          grind (splits := 4) (ematch := 3)

theorem prefetchFirst_step (count tiles : Nat) (s : PipeState) (t : Nat) (hs : Inv count tiles s)
    (ht : t < count) (hp : s.phase t = .start) :
    ((beforeRead (s.phase t) ∧ beforeRead Phase.fetch) ∨ (afterRead (s.phase t) ∧ afterRead Phase.fetch)) ∧
  Phase.fetch ≠ .start ∧
  (prefetch s.cta t s.tile).count = s.cta.count ∧
  (∀ u, u ≠ t → (prefetch s.cta t s.tile).queue u = s.cta.queue u) ∧
  ((prefetch s.cta t s.tile).queue t).committed = expectedGroups tiles t s.tile Phase.fetch ∧
  ((prefetch s.cta t s.tile).queue t).current = [] ∧
  ((prefetch s.cta t s.tile).queue t).retired = (List.range (landedTiles s.tile Phase.fetch)).map (cell t) ∧
  (∀ r ∈ (prefetch s.cta t s.tile).records, (r ∈ s.cta.records ∧ r.writer ≠ t) ∨
    (r.writer = t ∧ Phase.fetch = .ready ∧ r.addr = cell t s.tile)) := by
      refine ⟨?_, ?_⟩
      · have := @prefetchFirst_queue
        have h_inst := this count tiles s t hs ht hp
        obtain ⟨h_insta, h_instb⟩ := h_inst
        have h_inst := this count tiles s t hs ht hp
        obtain ⟨h_insta1, h_instb1⟩ := h_inst
        have h_inst := this count tiles s t hs ht hp
        (rw [hp]; clear hp)
        simp [beforeRead]
      · refine ⟨?_, ?_⟩
        · intro h
          first | assumption | rfl | contradiction
        · refine ⟨?_, ?_⟩
          · simp only [prefetch_rest]
          · refine ⟨?_, ?_⟩
            · intro u
              intro h
              have := @prefetch_facts
              grind (splits := 4) (ematch := 3)
            · refine ⟨?_, ?_⟩
              · (have h_inst := prefetchFirst_queue count tiles s t hs ht hp; simp only [h_inst])
              · refine ⟨?_, ?_⟩
                · simp only [prefetch_facts]
                · refine ⟨?_, ?_⟩
                  · (have h_inst := prefetchFirst_queue count tiles s t hs ht hp; simp only [h_inst])
                  · intro r
                    intro h
                    have h_inst := barrier_closed count tiles s hs t ht
                    have h_inst1 := barrier_size count tiles s hs
                    subst h_inst1
                    have h_inst1 := barrier_size (s.cta.step Op.syncThreads).count tiles s hs
                    have h_inst2 := prefetchFirst_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp
                    obtain ⟨h_inst2a, h_inst2b⟩ := h_inst2
                    have h_inst2 := prefetchFirst_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp
                    obtain ⟨h_inst2a1, h_inst2b1⟩ := h_inst2
                    have h_inst2 := prefetchFirst_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp
                    obtain ⟨h_inst2a2, h_inst2b2⟩ := h_inst2
                    have h_inst2 := prefetchFirst_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp
                    obtain ⟨h_inst2a3, h_inst2b3⟩ := h_inst2
                    have h_inst2 := prefetchFirst_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp
                    obtain ⟨h_inst2a4, h_inst2b4⟩ := h_inst2
                    have h_inst2 := prefetchFirst_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp
                    obtain ⟨h_inst2a5, h_inst2b5⟩ := h_inst2
                    have h_inst2 := prefetchFirst_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp
                    obtain ⟨h_inst2a6, h_inst2b6⟩ := h_inst2
                    have h_inst2 := prefetchFirst_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp
                    obtain ⟨h_inst2a7, h_inst2b7⟩ := h_inst2
                    grind [cell, prefetch, Cta.step, prefetch_facts, prefetch_rest, recorded_other]

theorem inv_prefetchFirst (count tiles : Nat) (s : PipeState) (t : Nat) (hs : Inv count tiles s)
    (ht : t < count) (hp : s.phase t = .start) :
    Inv count tiles ⟨setPhase s.phase t .fetch, s.tile, prefetch s.cta t s.tile⟩ := by exact inv_thread_step_of count tiles s t Phase.fetch (prefetch s.cta t s.tile) hs ht (prefetchFirst_step count tiles s t hs ht hp)

theorem prefetchNext_step (count tiles : Nat) (s : PipeState) (t : Nat) (hs : Inv count tiles s)
    (ht : t < count) (hp : s.phase t = .fetch)
    (more : s.tile + 1 < tiles) :
    ((beforeRead (s.phase t) ∧ beforeRead Phase.wait) ∨ (afterRead (s.phase t) ∧ afterRead Phase.wait)) ∧
  Phase.wait ≠ .start ∧
  (prefetch s.cta t (s.tile + 1)).count = s.cta.count ∧
  (∀ u, u ≠ t → (prefetch s.cta t (s.tile + 1)).queue u = s.cta.queue u) ∧
  ((prefetch s.cta t (s.tile + 1)).queue t).committed = expectedGroups tiles t s.tile Phase.wait ∧
  ((prefetch s.cta t (s.tile + 1)).queue t).current = [] ∧
  ((prefetch s.cta t (s.tile + 1)).queue t).retired = (List.range (landedTiles s.tile Phase.wait)).map (cell t) ∧
  (∀ r ∈ (prefetch s.cta t (s.tile + 1)).records, (r ∈ s.cta.records ∧ r.writer ≠ t) ∨
    (r.writer = t ∧ Phase.wait = .ready ∧ r.addr = cell t s.tile)) := by
      refine ⟨?_, ?_⟩
      · have h_inst := prefetchNext_queue count tiles s t hs ht hp more
        obtain ⟨h_insta, h_instb⟩ := h_inst
        have h_inst := prefetchNext_queue count tiles s t hs ht hp more
        obtain ⟨h_insta1, h_instb1⟩ := h_inst
        have h_inst := prefetchNext_queue count tiles s t hs ht hp more
        obtain ⟨h_insta2, h_instb2⟩ := h_inst
        have h_inst := prefetchNext_queue count tiles s t hs ht hp more
        (rw [hp]; clear hp)
        simp [beforeRead]
      · refine ⟨?_, ?_⟩
        · intro h
          first | assumption | rfl | contradiction
        · refine ⟨?_, ?_⟩
          · simp only [prefetch_rest]
          · refine ⟨?_, ?_⟩
            · intro u
              intro h
              (
                have := @prefetch_facts
                grind (splits := 4) (ematch := 3)
              )
            · refine ⟨?_, ?_⟩
              · (have h_inst := prefetchNext_queue count tiles s t hs ht hp more; simp only [h_inst])
              · refine ⟨?_, ?_⟩
                · simp only [prefetch_facts]
                · refine ⟨?_, ?_⟩
                  · (have h_inst := prefetchNext_queue count tiles s t hs ht hp more; simp only [h_inst])
                  · intro r
                    intro h
                    have h_inst1 := barrier_size count tiles s hs
                    subst h_inst1
                    have h_inst2 := prefetchNext_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp more
                    obtain ⟨h_inst2a, h_inst2b⟩ := h_inst2
                    have h_inst2 := prefetchNext_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp more
                    obtain ⟨h_inst2a1, h_inst2b1⟩ := h_inst2
                    have h_inst2 := prefetchNext_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp more
                    obtain ⟨h_inst2a2, h_inst2b2⟩ := h_inst2
                    have h_inst2 := prefetchNext_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp more
                    obtain ⟨h_inst2a3, h_inst2b3⟩ := h_inst2
                    have h_inst2 := prefetchNext_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp more
                    obtain ⟨h_inst2a4, h_inst2b4⟩ := h_inst2
                    have h_inst2 := prefetchNext_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp more
                    obtain ⟨h_inst2a5, h_inst2b5⟩ := h_inst2
                    have h_inst2 := prefetchNext_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp more
                    obtain ⟨h_inst2a6, h_inst2b6⟩ := h_inst2
                    have h_inst2 := prefetchNext_queue (s.cta.step Op.syncThreads).count tiles s t hs ht hp more
                    obtain ⟨h_inst2a7, h_inst2b7⟩ := h_inst2
                    grind [cell, prefetch, Cta.step, prefetch_facts, prefetch_rest, recorded_other]

theorem inv_prefetchNext (count tiles : Nat) (s : PipeState) (t : Nat) (hs : Inv count tiles s)
    (ht : t < count) (hp : s.phase t = .fetch) (more : s.tile + 1 < tiles) :
    Inv count tiles ⟨setPhase s.phase t .wait, s.tile, prefetch s.cta t (s.tile + 1)⟩ := by exact inv_thread_step_of count tiles s t Phase.wait (prefetch s.cta t (s.tile + 1)) hs ht (prefetchNext_step count tiles s t hs ht hp more)

theorem noMoreTiles_step (count tiles : Nat) (s : PipeState) (t : Nat) (hs : Inv count tiles s)
    (ht : t < count) (hp : s.phase t = .fetch)
    (last : ¬ s.tile + 1 < tiles) :
    ((beforeRead (s.phase t) ∧ beforeRead Phase.wait) ∨ (afterRead (s.phase t) ∧ afterRead Phase.wait)) ∧
  Phase.wait ≠ .start ∧
  s.cta.count = s.cta.count ∧
  (∀ u, u ≠ t → s.cta.queue u = s.cta.queue u) ∧
  (s.cta.queue t).committed = expectedGroups tiles t s.tile Phase.wait ∧
  (s.cta.queue t).current = [] ∧
  (s.cta.queue t).retired = (List.range (landedTiles s.tile Phase.wait)).map (cell t) ∧
  (∀ r ∈ s.cta.records, (r ∈ s.cta.records ∧ r.writer ≠ t) ∨
    (r.writer = t ∧ Phase.wait = .ready ∧ r.addr = cell t s.tile)) := by
      refine ⟨?_, ?_⟩
      · (
          have h_inst := noMoreTiles_queue count tiles s t hs ht hp last
          obtain ⟨h_insta7, h_instb7⟩ := h_inst
          have h_inst := noMoreTiles_queue count tiles s t hs ht hp last
          obtain ⟨h_insta8, h_instb8⟩ := h_inst
          have h_inst := noMoreTiles_queue count tiles s t hs ht hp last
          obtain ⟨h_insta9, h_instb9⟩ := h_inst
          have h_inst := noMoreTiles_queue count tiles s t hs ht hp last
          obtain ⟨h_insta10, h_instb10⟩ := h_inst
          (rw [hp]; clear hp)
          simp [beforeRead]
        )
      · refine ⟨?_, ?_⟩
        · intro h
          first | assumption | rfl | contradiction
        · refine ⟨?_, ?_⟩
          · exact Eq.refl s.cta.count
          · refine ⟨?_, ?_⟩
            · intro u
              intro h
              exact Eq.refl (s.cta.queue u)
            · refine ⟨?_, ?_⟩
              · (have h_inst := noMoreTiles_queue count tiles s t hs ht hp last; simp only [h_inst])
              · refine ⟨?_, ?_⟩
                · apply Inv.closed <;> assumption
                · refine ⟨?_, ?_⟩
                  · (have h_inst := noMoreTiles_queue count tiles s t hs ht hp last; simp only [h_inst])
                  · have := @recorded_other
                    grind (splits := 4) (ematch := 3)

theorem inv_noMoreTiles (count tiles : Nat) (s : PipeState) (t : Nat) (hs : Inv count tiles s)
    (ht : t < count) (hp : s.phase t = .fetch) (last : ¬ s.tile + 1 < tiles) :
    Inv count tiles ⟨setPhase s.phase t .wait, s.tile, s.cta⟩ := by exact inv_thread_step_of count tiles s t Phase.wait s.cta hs ht (noMoreTiles_step count tiles s t hs ht hp last)

theorem range_map_succ (f : Nat → Nat) (k : Nat) :
    (List.range (k + 1)).map f = (List.range k).map f ++ [f k] := by simp [List.range_succ]

theorem waitGroup_two (a b : Nat) (done : List Nat) :
    AsyncState.waitGroup 1 ⟨[[a], [b]], [], done⟩ = ⟨[[b]], [], done ++ [a]⟩ := by simp [AsyncState.waitGroup]

theorem waitGroup_last (a : Nat) (done : List Nat) :
    AsyncState.waitGroup 0 ⟨[[a]], [], done⟩ = ⟨[], [], done ++ [a]⟩ := by simp [AsyncState.waitGroup]

theorem landing_last (c : Cta) (t a : Nat) (h : (c.queue t).committed = [[a]]) :
    c.landing t 0 = [a] := by simp [Cta.landing, h]

theorem async_ext (q : AsyncState) (gs : List (List Nat)) (cur done : List Nat)
    (h₁ : q.committed = gs) (h₂ : q.current = cur) (h₃ : q.retired = done) :
    q = ⟨gs, cur, done⟩ := by
      subst h₁
      subst h₂
      subst h₃
      first | assumption | rfl | contradiction

theorem wait_committed (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait) :
    (s.cta.queue t).committed = expectedGroups tiles t s.tile .wait := by
      have hs_1 := hs.groups
      grind (splits := 4) (ematch := 3)

theorem wait_retired (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait) :
    (s.cta.queue t).retired = (List.range s.tile).map (cell t) := by
      have h_inst3 := queue_retired count tiles s t Phase.wait hs ht hp
      assumption

theorem wait_queue (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait) :
    s.cta.queue t =
      ⟨expectedGroups tiles t s.tile .wait, [], (List.range s.tile).map (cell t)⟩ := by exact async_ext _ _ _ _ (wait_committed count tiles s t hs ht hp) (hs.closed t ht) (wait_retired count tiles s t hs ht hp)

theorem expected_wait (tiles t k : Nat) :
    (k + 1 < tiles → expectedGroups tiles t k .wait = [[cell t k], [cell t (k + 1)]]) ∧
    (¬ k + 1 < tiles → expectedGroups tiles t k .wait = [[cell t k]]) := by simp [expectedGroups]

theorem wait_queue_more (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait)
    (more : s.tile + 1 < tiles) : s.cta.queue t =
      ⟨[[cell t s.tile], [cell t (s.tile + 1)]], [], (List.range s.tile).map (cell t)⟩ := by
        (
          unfold PtxSim.Formal.Pipeline.cell
          rw [PtxSim.Formal.Pipeline.wait_queue count tiles s t hs ht hp]
          (
            (
              have hs_1 := hs.first
              have hs_2 := hs.recorded
              have hs_3 := hs.groups
              have hs_4 := hs.side
              have hs_5 := hs.log
              have hs_6 := fun r a => (hs.recorded r a).right.left
              have hs_7 := hs.closed
              have hs_8 := fun r a => (hs.recorded r a).left
            )
            induction t <;> simp_all [PtxSim.Formal.Pipeline.expectedGroups, PtxSim.Formal.Pipeline.cell, PtxSim.Formal.Pipeline.beforeRead, PtxSim.Formal.Pipeline.afterRead, PtxSim.Formal.Pipeline.landedTiles]
          )
        )

theorem wait_queue_last (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait)
    (last : ¬ s.tile + 1 < tiles) : s.cta.queue t =
      ⟨[[cell t s.tile]], [], (List.range s.tile).map (cell t)⟩ := by
        (
          unfold PtxSim.Formal.Pipeline.cell
          rw [PtxSim.Formal.Pipeline.wait_queue count tiles s t hs ht hp]
          unfold PtxSim.Formal.Pipeline.expectedGroups PtxSim.Formal.Pipeline.cell
          exact PtxSim.Formal.Pipeline.async_ext _ _ _ _ ((PtxSim.Formal.Pipeline.expected_wait tiles t _).2 last) rfl rfl
        )

theorem wait_group_more (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait)
    (more : s.tile + 1 < tiles) : (s.cta.queue t).waitGroup 1 =
      ⟨[[cell t (s.tile + 1)]], [], (List.range (s.tile + 1)).map (cell t)⟩ := by
        (
          unfold PtxSim.Formal.Pipeline.AsyncState.waitGroup PtxSim.Formal.Pipeline.cell
          rw [PtxSim.Formal.Pipeline.wait_queue_more count tiles s t hs ht hp more]
          rw [PtxSim.Formal.Pipeline.range_map_succ _ _]
          exact PtxSim.Formal.Pipeline.waitGroup_two _ _ _
        )

theorem wait_group_last (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait)
    (last : ¬ s.tile + 1 < tiles) : (s.cta.queue t).waitGroup 0 =
      ⟨[], [], (List.range (s.tile + 1)).map (cell t)⟩ := by
        (
          unfold PtxSim.Formal.Pipeline.AsyncState.waitGroup PtxSim.Formal.Pipeline.cell
          rw [PtxSim.Formal.Pipeline.wait_queue_last count tiles s t hs ht hp last]
          rw [PtxSim.Formal.Pipeline.range_map_succ _ _]
          exact PtxSim.Formal.Pipeline.waitGroup_last _ _
        )

theorem landing_two (c : Cta) (t a b : Nat) (h : (c.queue t).committed = [[a], [b]]) :
    c.landing t 1 = [a] := by simp [Cta.landing, h]

theorem wait_groups_more (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait)
    (more : s.tile + 1 < tiles) :
    (s.cta.queue t).committed = [[cell t s.tile], [cell t (s.tile + 1)]] := by
      have h_inst := wait_queue_more count tiles s t hs ht hp more
      simp only [h_inst]

theorem wait_landing_more (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait)
    (more : s.tile + 1 < tiles) : s.cta.landing t 1 = [cell t s.tile] := by exact landing_two _ t _ _ (wait_groups_more count tiles s t hs ht hp more)

theorem wait_landing_last (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait)
    (last : ¬ s.tile + 1 < tiles) : s.cta.landing t 0 = [cell t s.tile] := by
      apply landing_last
      have h_inst := wait_queue_last count tiles s t hs ht hp last
      simp only [h_inst]

theorem wait_lands_more (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait)
    (more : s.tile + 1 < tiles) :
    (s.cta.queue t).waitGroup 1 =
      ⟨[[cell t (s.tile + 1)]], [], (List.range (s.tile + 1)).map (cell t)⟩ ∧
    s.cta.landing t 1 = [cell t s.tile] := by exact ⟨wait_group_more count tiles s t hs ht hp more, wait_landing_more count tiles s t hs ht hp more⟩

theorem wait_lands_last (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait)
    (last : ¬ s.tile + 1 < tiles) :
    (s.cta.queue t).waitGroup 0 = ⟨[], [], (List.range (s.tile + 1)).map (cell t)⟩ ∧
    s.cta.landing t 0 = [cell t s.tile] := by exact ⟨wait_group_last count tiles s t hs ht hp last, wait_landing_last count tiles s t hs ht hp last⟩

theorem landing_if (c : Cta) (t k tiles : Nat) (as : List Nat)
    (more : k + 1 < tiles → c.landing t 1 = as) (last : ¬ k + 1 < tiles → c.landing t 0 = as) :
    c.landing t (if k + 1 < tiles then 1 else 0) = as := by grind

theorem wait_current_landing (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait) :
    s.cta.landing t (if s.tile + 1 < tiles then 1 else 0) = [cell t s.tile] := by exact landing_if _ t _ tiles _ (fun a => (wait_lands_more count tiles s t hs ht hp a).2) fun a => (wait_lands_last count tiles s t hs ht hp a).2

/-- Exactly the current tile lands in `wait_group(1)`, or in `wait_group(0)` at the end. -/
theorem wait_lands_current (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .wait) :
    (s.cta.queue t).waitGroup (if s.tile + 1 < tiles then 1 else 0) =
      ⟨if s.tile + 1 < tiles then [[cell t (s.tile + 1)]] else [], [],
        (List.range (s.tile + 1)).map (cell t)⟩ ∧
    s.cta.landing t (if s.tile + 1 < tiles then 1 else 0) = [cell t s.tile] := by
      refine ⟨?_, ?_⟩
      · have h_inst := wait_queue count tiles s t hs ht hp
        have h_inst1 := barrier_size count tiles s hs
        subst h_inst1
        have := @wait_lands_more
        have := @wait_lands_last
        grind (splits := 4) (ematch := 3)
      · apply wait_current_landing <;> assumption

theorem wait_facts (c : Cta) (t n : Nat) :
    (c.step (.wait t n)).count = c.count ∧
    (c.step (.wait t n)).queue t = (c.queue t).waitGroup n ∧
    (∀ u, u ≠ t → (c.step (.wait t n)).queue u = c.queue u) ∧
    (c.step (.wait t n)).records = c.records ++ (c.landing t n).map (RetiredCopy.fresh t) := by
      refine ⟨?_, ?_⟩
      · simp only [Cta.step, Cta.setQueue]
      · refine ⟨?_, ?_⟩
        · simp only [Cta.step]
          simp [Cta.setQueue]
        · refine ⟨?_, ?_⟩
          · simp only [Cta.step]
            simp only [Cta.setQueue]
            grind (splits := 4) (ematch := 3)
          · simp only [Cta.step, Cta.setQueue]

theorem expected_ready (tiles t k : Nat) : expectedGroups tiles t k .ready =
    if k + 1 < tiles then [[cell t (k + 1)]] else [] := by exact (expected_after tiles t k).1

theorem append_fresh_mem (t : Nat) (rs : List RetiredCopy) (as : List Nat) (r : RetiredCopy)
    (h : r ∈ rs ++ as.map (RetiredCopy.fresh t)) :
    r ∈ rs ∨ ∃ a ∈ as, r.writer = t ∧ r.addr = a := by
      fun_induction List.map (RetiredCopy.fresh t) as <;> simp_all [RetiredCopy.fresh]
      grind (splits := 4) (ematch := 3)

theorem wait_record_mem (c : Cta) (t n : Nat) (r : RetiredCopy)
    (h : r ∈ (c.step (.wait t n)).records) :
    r ∈ c.records ∨ ∃ a ∈ c.landing t n, r.writer = t ∧ r.addr = a := by exact append_fresh_mem t _ _ r h

theorem wait_recorded (count tiles : Nat) (s : PipeState) (t : Nat) (hs : Inv count tiles s)
    (ht : t < count) (hp : s.phase t = .wait) :
    ∀ r ∈ (s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))).records,
      (r ∈ s.cta.records ∧ r.writer ≠ t) ∨
      (r.writer = t ∧ Phase.ready = .ready ∧ r.addr = cell t s.tile) := by
        intro r
        intro h
        (
          have hs_1 := hs.recorded
          have hs_2 := fun r a => (hs.recorded r a).right.left
          have hs_3 := fun r a => (hs.recorded r a).left
          have hs_6 := hs.groups
          have hs_7 := hs.log
          have hs_8 := hs.closed
        )
        have h_inst := hs_6 t ht
        simp only
        have h_inst6 := wait_record_mem s.cta t (if s.tile + 1 < tiles then 1 else 0) r h
        have h_inst8 := wait_lands_current count tiles s t hs ht hp
        obtain ⟨h_inst8a, h_inst8b⟩ := h_inst8
        grind (splits := 4) (ematch := 3)

theorem wait_step (count tiles : Nat) (s : PipeState) (t : Nat) (hs : Inv count tiles s)
    (ht : t < count) (hp : s.phase t = .wait) :
    ((beforeRead (s.phase t) ∧ beforeRead Phase.ready) ∨ (afterRead (s.phase t) ∧ afterRead Phase.ready)) ∧
  Phase.ready ≠ .start ∧
  (s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))).count = s.cta.count ∧
  (∀ u, u ≠ t → (s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))).queue u = s.cta.queue u) ∧
  ((s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))).queue t).committed = expectedGroups tiles t s.tile Phase.ready ∧
  ((s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))).queue t).current = [] ∧
  ((s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))).queue t).retired = (List.range (landedTiles s.tile Phase.ready)).map (cell t) ∧
  (∀ r ∈ (s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))).records, (r ∈ s.cta.records ∧ r.writer ≠ t) ∨
    (r.writer = t ∧ Phase.ready = .ready ∧ r.addr = cell t s.tile)) := by
      refine ⟨?_, ?_⟩
      · (rw [hp]; clear hp)
        simp [beforeRead]
      · refine ⟨?_, ?_⟩
        · intro h
          contradiction
        · refine ⟨?_, ?_⟩
          · rfl
          · refine ⟨?_, ?_⟩
            · (
                have := @wait_facts
                simp_all
              )
            · refine ⟨?_, ?_⟩
              · (
                  rw [expected_ready]
                  simp only [wait_facts]
                  (have h_inst := wait_lands_current count tiles s t hs ht hp; simp only [h_inst])
                )
              · refine ⟨?_, ?_⟩
                · (
                    simp only [wait_facts]
                    apply barrier_closed <;> assumption
                  )
                · refine ⟨?_, ?_⟩
                  · simp only [wait_facts]
                    (have h_inst1 := wait_lands_current count tiles s t hs ht hp; simp only [h_inst1])
                    simp only [landedTiles]
                  · intro r
                    apply wait_recorded <;> assumption

theorem inv_waitCurrent (count tiles : Nat) (s : PipeState) (t : Nat) (hs : Inv count tiles s)
    (ht : t < count) (hp : s.phase t = .wait) :
    Inv count tiles ⟨setPhase s.phase t .ready, s.tile,
      s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))⟩ := by exact inv_thread_step_of count tiles s t Phase.ready (s.cta.step (Op.wait t (if s.tile + 1 < tiles then 1 else 0))) hs ht (wait_step count tiles s t hs ht hp)

theorem inv_barrierReady (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s)
    (all : ∀ t, t < count → s.phase t = .ready) :
    Inv count tiles ⟨fun _ => .load, s.tile, s.cta.step .syncThreads⟩ := by
      (
        have hs_1 := hs.recorded
        have hs_2 := hs.groups
        have hs_4 := hs.log
        have hs_5 := fun r a => (hs.recorded r a).left
        have hs_7 := hs.size
        have hs_8 := hs.closed
      )
      constructor
      · assumption
      · simp [afterRead]
      · intro t
        intro h
        intro h1
        contradiction
      · intro t
        intro h
        subst hs_7
        (have h_inst := all t h; simp only)
        have h_inst7 := queue_committed s.cta.count tiles s t Phase.ready hs h h_inst
        assumption
      · intro t
        intro h
        subst hs_7
        apply barrier_closed <;> assumption
      · intro t
        intro h
        subst hs_7
        (have h_inst := all t h; simp only)
        have h_inst6 := queue_retired s.cta.count tiles s t Phase.ready hs h h_inst
        assumption
      · intro r
        intro h
        refine ⟨?_, ?_⟩
        · subst hs_7
          contradiction
        · refine ⟨?_, ?_⟩
          · subst hs_7
            contradiction
          · subst hs_7
            contradiction

theorem consume_step (count tiles : Nat) (s : PipeState) (t : Nat) (hs : Inv count tiles s)
    (ht : t < count) (hp : s.phase t = .load) :
    ((beforeRead (s.phase t) ∧ beforeRead Phase.consumed) ∨ (afterRead (s.phase t) ∧ afterRead Phase.consumed)) ∧
  Phase.consumed ≠ .start ∧
  s.cta.count = s.cta.count ∧
  (∀ u, u ≠ t → s.cta.queue u = s.cta.queue u) ∧
  (s.cta.queue t).committed = expectedGroups tiles t s.tile Phase.consumed ∧
  (s.cta.queue t).current = [] ∧
  (s.cta.queue t).retired = (List.range (landedTiles s.tile Phase.consumed)).map (cell t) ∧
  (∀ r ∈ s.cta.records, (r ∈ s.cta.records ∧ r.writer ≠ t) ∨
    (r.writer = t ∧ Phase.consumed = .ready ∧ r.addr = cell t s.tile)) := by
      refine ⟨?_, ?_⟩
      · (
          have h_inst := consume_queue count tiles s t hs ht hp
          obtain ⟨h_insta7, h_instb7⟩ := h_inst
          have h_inst := consume_queue count tiles s t hs ht hp
          obtain ⟨h_insta8, h_instb8⟩ := h_inst
          have h_inst := consume_queue count tiles s t hs ht hp
          obtain ⟨h_insta9, h_instb9⟩ := h_inst
          have h_inst := consume_queue count tiles s t hs ht hp
          obtain ⟨h_insta10, h_instb10⟩ := h_inst
          (rw [hp]; clear hp)
          simp [afterRead]
        )
      · refine ⟨?_, ?_⟩
        · intro h
          first | assumption | rfl | contradiction
        · refine ⟨?_, ?_⟩
          · exact Eq.refl s.cta.count
          · refine ⟨?_, ?_⟩
            · intro u
              intro h
              exact Eq.refl (s.cta.queue u)
            · refine ⟨?_, ?_⟩
              · (have h_inst := consume_queue count tiles s t hs ht hp; simp only [h_inst])
              · refine ⟨?_, ?_⟩
                · apply Inv.closed <;> assumption
                · refine ⟨?_, ?_⟩
                  · (have h_inst := consume_queue count tiles s t hs ht hp; simp only [h_inst])
                  · have := @recorded_other
                    grind (splits := 4) (ematch := 3)

theorem inv_consumeLdmatrix (count tiles : Nat) (s : PipeState) (t : Nat)
    (hs : Inv count tiles s) (ht : t < count) (hp : s.phase t = .load) :
    Inv count tiles ⟨setPhase s.phase t .consumed, s.tile, s.cta⟩ := by exact inv_thread_step_of count tiles s t Phase.consumed s.cta hs ht (consume_step count tiles s t hs ht hp)

theorem next_tile_facts (tiles k : Nat) (more : k + 1 < tiles) :
    (∀ t, expectedGroups tiles t (k + 1) .fetch = expectedGroups tiles t k .consumed) ∧
    landedTiles (k + 1) .fetch = landedTiles k .consumed ∧ beforeRead .fetch := by
      refine ⟨?_, ?_⟩
      · simp_all [expectedGroups]
      · refine ⟨?_, ?_⟩
        · simp only [landed_values]
        · simp [beforeRead]

theorem inv_barrierConsumed (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s)
    (all : ∀ t, t < count → s.phase t = .consumed) (more : s.tile + 1 < tiles) :
    Inv count tiles ⟨fun _ => .fetch, s.tile + 1, s.cta.step .syncThreads⟩ := by
      (
        have hs_1 := hs.recorded
        have hs_2 := hs.groups
        have hs_4 := hs.log
        have hs_5 := fun r a => (hs.recorded r a).left
        have hs_7 := hs.size
        have hs_8 := hs.closed
      )
      have h_inst := barrier_size count tiles s hs
      subst hs_7
      have h_inst1 := next_tile_facts tiles s.tile more
      obtain ⟨h_inst1a, h_inst1b⟩ := h_inst1
      obtain ⟨h_inst1ba, h_inst1bb⟩ := h_inst1b
      have h_inst1 := next_tile_facts tiles s.tile more
      obtain ⟨h_inst1a1, h_inst1b⟩ := h_inst1
      obtain ⟨h_inst1ba1, h_inst1bb1⟩ := h_inst1b
      have h_inst1 := next_tile_facts tiles s.tile more
      obtain ⟨h_inst1a2, h_inst1b⟩ := h_inst1
      obtain ⟨h_inst1ba2, h_inst1bb2⟩ := h_inst1b
      have h_inst1 := next_tile_facts tiles s.tile more
      obtain ⟨h_inst1a3, h_inst1b⟩ := h_inst1
      obtain ⟨h_inst1ba3, h_inst1bb3⟩ := h_inst1b
      have h_inst1 := next_tile_facts tiles s.tile more
      obtain ⟨h_inst1a4, h_inst1b⟩ := h_inst1
      obtain ⟨h_inst1ba4, h_inst1bb4⟩ := h_inst1b
      have h_inst1 := next_tile_facts tiles s.tile more
      obtain ⟨h_inst1a5, h_inst1b⟩ := h_inst1
      obtain ⟨h_inst1ba5, h_inst1bb5⟩ := h_inst1b
      have h_inst1 := next_tile_facts tiles s.tile more
      obtain ⟨h_inst1a6, h_inst1b⟩ := h_inst1
      obtain ⟨h_inst1ba6, h_inst1bb6⟩ := h_inst1b
      have h_inst1 := next_tile_facts tiles s.tile more
      obtain ⟨h_inst1a7, h_inst1b⟩ := h_inst1
      obtain ⟨h_inst1ba7, h_inst1bb7⟩ := h_inst1b
      have h_inst1 := next_tile_facts tiles s.tile more
      obtain ⟨h_inst1a8, h_inst1b⟩ := h_inst1
      simp_all [inv_barrier, next_tile_facts]

theorem finish_facts (tiles k : Nat) (last : ¬ k + 1 < tiles) :
    (∀ t, expectedGroups tiles t k .done = expectedGroups tiles t k .consumed) ∧
    landedTiles k .done = landedTiles k .consumed := by exact ⟨fun t => (expected_after tiles t k).2.2.2 last, (landed_values _).1⟩

theorem inv_finish (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s)
    (all : ∀ t, t < count → s.phase t = .consumed) (last : ¬ s.tile + 1 < tiles) :
    Inv count tiles ⟨fun _ => .done, s.tile, s.cta.step .syncThreads⟩ := by
      (
        have hs_1 := hs.recorded
        have hs_2 := hs.groups
        have hs_3 := hs.log
        have hs_4 := fun r a => (hs.recorded r a).left
        have hs_5 := fun r a => (hs.recorded r a).right.left
        have hs_6 := hs.size
        have hs_7 := hs.closed
        have hs_8 := hs.side
      )
      have h_inst := barrier_size count tiles s hs
      subst hs_6
      have := @inv_barrier
      have := @finish_facts
      grind (splits := 4) (ematch := 3)

theorem inv_step_at (count tiles k : Nat) (s : PipeState) (f : Nat → Phase) (c : Cta)
    (pos : 0 < tiles) (hs : Inv count tiles s) (h : Step count tiles s ⟨f, k, c⟩) :
    Inv count tiles ⟨f, k, c⟩ := by
      cases h <;> try first | grind [PtxSim.Formal.Pipeline.Inv, cases PtxSim.Formal.Pipeline.Inv, PtxSim.Formal.Pipeline.Step, cases PtxSim.Formal.Pipeline.Step] | (simp_all []; done) | (simp_all []; omega) | solve_by_elim (maxDepth := 6) [PtxSim.Formal.Pipeline.Inv.mk]
      · rename_i t ht hp
        apply _root_.PtxSim.Formal.Pipeline.inv_prefetchFirst <;> assumption
      · rename_i t ht hp h
        apply _root_.PtxSim.Formal.Pipeline.inv_prefetchNext <;> assumption
      · rename_i t ht hp h
        apply _root_.PtxSim.Formal.Pipeline.inv_noMoreTiles <;> assumption
      · rename_i t ht hp
        apply _root_.PtxSim.Formal.Pipeline.inv_waitCurrent <;> assumption
      · rename_i h
        apply _root_.PtxSim.Formal.Pipeline.inv_barrierReady <;> assumption
      · rename_i t ht hp
        apply _root_.PtxSim.Formal.Pipeline.inv_consumeLdmatrix <;> assumption
      · rename_i h h_1
        apply _root_.PtxSim.Formal.Pipeline.inv_barrierConsumed <;> assumption
      · rename_i h h_1
        apply _root_.PtxSim.Formal.Pipeline.inv_finish <;> assumption

theorem inv_step (count tiles : Nat) (s s' : PipeState) (pos : 0 < tiles)
    (hs : Inv count tiles s) (h : Step count tiles s s') : Inv count tiles s' := by exact inv_step_at count tiles _ s _ _ pos hs h

theorem inv_reachable (count tiles : Nat) (s : PipeState) (pos : 0 < tiles)
    (h : Reachable count tiles s) : Inv count tiles s := by
      induction h <;> try first | grind [Inv, cases Inv, Reachable, cases Reachable] | (simp_all []; done) | (simp_all []; omega) | solve_by_elim (maxDepth := 6) [Inv.mk]
      · exact inv_init count tiles
      · rename_i s1 s' hs h hs_ih
        exact inv_step count tiles s1 s' pos hs_ih h

theorem cell_next_ne (t u k : Nat) : cell t k ≠ cell u (k + 1) := by
  (
    unfold cell
    omega
  )

theorem load_not_before : ¬ beforeRead .load ∧ Phase.load ≠ .done := by simp [beforeRead]

theorem after_not (p : Phase) (h : afterRead p) : p ≠ .ready ∧ p ≠ .fetch := by
  refine ⟨?_, ?_⟩
  · grind [afterRead]
  · grind [afterRead]

theorem side_load (f : Nat → Phase) (count reader : Nat)
    (side : (∀ t, t < count → beforeRead (f t)) ∨ (∀ t, t < count → afterRead (f t)) ∨
      (∀ t, t < count → f t = .done))
    (hr : reader < count) (hp : f reader = .load) : ∀ t, t < count → afterRead (f t) := by
      have := @load_not_before
      grind (splits := 4) (ematch := 3)

theorem load_after (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (reader : Nat)
    (hr : reader < count) (hp : s.phase reader = .load) :
    ∀ t, t < count → afterRead (s.phase t) := by
      (
        intro t a
        exact side_load _ count reader hs.side hr hp t a
      )

theorem load_no_record (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s)
    (reader : Nat) (hr : reader < count) (hp : s.phase reader = .load) :
    ∀ r ∈ s.cta.records, False := by
      intro r
      intro h
      have := @load_after
      have := @Inv.recorded
      grind [afterRead, cell]

/-- While someone reads, everybody is past the barrier and no landed copy awaits one. -/
theorem load_side (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (reader : Nat)
    (hr : reader < count) (hp : s.phase reader = .load) :
    (∀ t, t < count → afterRead (s.phase t)) ∧ ∀ r ∈ s.cta.records, False := by exact ⟨load_after count tiles s hs reader hr hp, load_no_record count tiles s hs reader hr hp⟩

theorem inflight_eq (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (ht : t < count) :
    (s.cta.queue t).inflight = (expectedGroups tiles t s.tile (s.phase t)).flatten := by
      (
        have hs_1 := hs.groups
        have hs_5 := hs.closed
      )
      rw [AsyncState.inflight]
      grind (splits := 4) (ematch := 3)

theorem expected_after_mem (tiles t k x : Nat) (p : Phase) (hp : afterRead p)
    (h : x ∈ (expectedGroups tiles t k p).flatten) : x = cell t (k + 1) := by grind [cell, afterRead, expectedGroups, expectedGroups, afterRead]

theorem landed_after (k : Nat) (p : Phase) (h : afterRead p) : landedTiles k p = k + 1 := by grind [afterRead, landedTiles, afterRead]

theorem afterRead_inflight (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s)
    (t : Nat) (ht : t < count) (hp : afterRead (s.phase t)) (u : Nat) :
    cell u s.tile ∉ (s.cta.queue t).inflight := by
      (
        rw [PtxSim.Formal.Pipeline.inflight_eq count tiles s hs t ht]
        exact fun h => PtxSim.Formal.Pipeline.cell_next_ne u t _ (PtxSim.Formal.Pipeline.expected_after_mem tiles t _ _ _ hp h)
      )

/-- While someone may still prefetch the next tile, only its own copy of it can be in flight
later. Nobody has issued the part of `t`, because `t` itself is in `fetch`. -/
theorem fetch_inflight (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s)
    (t u : Nat) (_ht : t < count) (hu : u < count) (hp : s.phase t = .fetch) :
    cell t (s.tile + 1) ∉ (s.cta.queue u).inflight := by
      (
        rw [PtxSim.Formal.Pipeline.inflight_eq count tiles s hs u hu]
        unfold PtxSim.Formal.Pipeline.expectedGroups PtxSim.Formal.Pipeline.cell
        (
          intro h
          grind (splits := 4) (ematch := 3)
        )
      )

theorem read_clear (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s)
    (reader writer : Nat) (hr : reader < count) (hp : s.phase reader = .load) :
    s.cta.checkSmemRead reader (cell writer s.tile) = false := by
      rw [check_clear_iff]
      refine ⟨?_, ?_⟩
      · intro t
        intro h
        intro h1
        have h_inst := load_side count tiles s hs reader hr hp
        obtain ⟨h_insta, h_instb⟩ := h_inst
        have h_inst := load_side count tiles s hs reader hr hp
        obtain ⟨h_insta1, h_instb1⟩ := h_inst
        have h_inst := load_side count tiles s hs reader hr hp
        obtain ⟨h_insta2, h_instb2⟩ := h_inst
        have h_inst := load_side count tiles s hs reader hr hp
        obtain ⟨h_insta3, h_instb3⟩ := h_inst
        have h_inst := load_side count tiles s hs reader hr hp
        obtain ⟨h_insta4, h_instb4⟩ := h_inst
        have h_inst := load_side count tiles s hs reader hr hp
        obtain ⟨h_insta5, h_instb5⟩ := h_inst
        have h_inst := load_side count tiles s hs reader hr hp
        obtain ⟨h_insta6, h_instb6⟩ := h_inst
        have h_inst := load_side count tiles s hs reader hr hp
        obtain ⟨h_insta7, h_instb7⟩ := h_inst
        have h_inst := load_side count tiles s hs reader hr hp
        grind [AsyncState.inflight, cell, afterRead, Inv.size, afterRead_inflight]
      · intro r
        intro h
        intro h1
        have := @Inv.size
        have := @check_clear_iff
        have := @load_after
        have := @load_no_record
        grind (splits := 4) (ematch := 3)

theorem read_landed (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s)
    (reader writer : Nat) (hr : reader < count) (hp : s.phase reader = .load)
    (hw : writer < count) :
    (s.cta.queue writer).retired = (List.range (s.tile + 1)).map (cell writer) := by grind [Inv.log, load_after, landed_after]

theorem fetch_no_reader (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (ht : t < count) (hp : s.phase t = .fetch) :
    ∀ u, u < count → s.phase u ≠ .load := by
      have := @load_after
      have := @after_not
      grind (splits := 4) (ematch := 3)

theorem fetch_clear (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (ht : t < count) (hp : s.phase t = .fetch) :
    ∀ reader, s.cta.checkSmemRead reader (cell t (s.tile + 1)) = false := by
      intro reader
      have h_inst := Inv.size hs
      subst h_inst
      rw [check_clear_iff]
      refine ⟨?_, ?_⟩
      · grind [AsyncState.inflight, cell, fetch_inflight]
      · intro r
        intro h
        intro h1
        induction reader <;> try first | grind [RetiredCopy.visibleTo, AsyncState.inflight, expectedGroups, cell, Inv, cases Inv, Nat.mod_lt, Nat.div_add_mod, Nat.testBit_succ, List.flatten_cons] | (simp_all [RetiredCopy.visibleTo, AsyncState.inflight, expectedGroups, cell, Nat.testBit_succ, List.flatten_cons]; done) | (simp_all [RetiredCopy.visibleTo, AsyncState.inflight, expectedGroups, cell, Nat.testBit_succ, List.flatten_cons]; omega)

theorem inv_safe (count tiles : Nat) (s : PipeState) (h : Inv count tiles s) :
    Safe count tiles s := by
      (
        unfold Safe
        exact ⟨fun reader a a1 writer a2 => ⟨read_clear count tiles s h reader writer a a1, read_landed count tiles s h reader writer a a1 a2⟩, fun t a a1 a2 => ⟨fetch_no_reader count tiles s h t a a1, fetch_clear count tiles s h t a a1⟩⟩
      )

/-- The pipeline without tiles: no thread leaves `start` except to `done`, and shared memory
is never touched. -/
def Idle (count : Nat) (s : PipeState) : Prop :=
  (∀ t, t < count → s.phase t = .start ∨ s.phase t = .done) ∧
    s.tile = 0 ∧ s.cta = Cta.init count

theorem idle_no_first (count : Nat) (s : PipeState) (hs : Idle count s) (t : Nat)
    (ht : t < count) (p : Phase) (hp : s.phase t = p) : p = .start ∨ p = .done := by
      subst hp
      have hs_1 := hs.left
      exact hs_1 t ht

theorem idle_barrier (count : Nat) (s : PipeState) (hs : Idle count s) :
    s.cta.step .syncThreads = Cta.init count := by simp [Cta.step, Cta.init, hs.2.2]

theorem idle_ready (count : Nat) (s : PipeState) (hs : Idle count s)
    (all : ∀ t, t < count → s.phase t = .ready) :
    Idle count ⟨fun _ => .load, s.tile, s.cta.step .syncThreads⟩ := by grind [Idle, Cta.init, Cta.step]

theorem idle_consumed (count : Nat) (s : PipeState) (hs : Idle count s)
    (_all : ∀ t, t < count → s.phase t = .consumed) :
    Idle count ⟨fun _ => .done, s.tile, s.cta.step .syncThreads⟩ := by
      have hs_3 := hs.right.left
      have h_inst := idle_barrier count s hs
      simp only [h_inst]
      simp [Idle, Cta.init]
      exact hs_3

theorem idle_done (count : Nat) (s : PipeState) (hs : Idle count s) :
    Idle count ⟨fun _ => .done, s.tile, s.cta⟩ := by simp [Idle, hs.2.1, hs.2.2]

theorem idle_step_at (count k : Nat) (s : PipeState) (f : Nat → Phase) (c : Cta)
    (hs : Idle count s) (h : Step count 0 s ⟨f, k, c⟩) : Idle count ⟨f, k, c⟩ := by
      (
        have hs_1 := hs.left
        have hs_2 := hs.right.right
        have hs_3 := hs.right.left
      )
      have h_inst := PtxSim.Formal.Pipeline.idle_done count s hs
      cases h <;> try first | grind [PtxSim.Formal.Pipeline.Idle, PtxSim.Formal.Pipeline.Cta.init, PtxSim.Formal.Pipeline.AsyncState.empty, PtxSim.Formal.Pipeline.Step, cases PtxSim.Formal.Pipeline.Step] | (simp_all [PtxSim.Formal.Pipeline.Idle, PtxSim.Formal.Pipeline.Cta.init, PtxSim.Formal.Pipeline.AsyncState.empty]; done) | (simp_all [PtxSim.Formal.Pipeline.Idle, PtxSim.Formal.Pipeline.Cta.init, PtxSim.Formal.Pipeline.AsyncState.empty]; omega)
      · rename_i h
        apply PtxSim.Formal.Pipeline.idle_ready <;> assumption
      · rename_i h h_1
        apply PtxSim.Formal.Pipeline.idle_consumed <;> assumption

theorem idle_reachable (count : Nat) (s : PipeState) (h : Reachable count 0 s) :
    Idle count s := by
      induction h <;> try first | grind [PtxSim.Formal.Pipeline.Idle, PtxSim.Formal.Pipeline.Cta.init, PtxSim.Formal.Pipeline.AsyncState.empty, PtxSim.Formal.Pipeline.Reachable, cases PtxSim.Formal.Pipeline.Reachable] | (simp_all [PtxSim.Formal.Pipeline.Idle, PtxSim.Formal.Pipeline.Cta.init, PtxSim.Formal.Pipeline.AsyncState.empty]; done) | (simp_all [PtxSim.Formal.Pipeline.Idle, PtxSim.Formal.Pipeline.Cta.init, PtxSim.Formal.Pipeline.AsyncState.empty]; omega)
      rename_i s1 s' hs h hs_ih
      exact PtxSim.Formal.Pipeline.idle_step_at _ _ _ _ _ hs_ih h

theorem idle_cta (count : Nat) (s : PipeState) (hs : Idle count s) : s.cta = Cta.init count := by exact hs.2.2

theorem idle_queue (count : Nat) (s : PipeState) (hs : Idle count s) (t : Nat) :
    s.cta.queue t = AsyncState.empty := by
      (
        have hs_1 := hs.right.right
        have hs_2 := hs.left
        have hs_3 := hs.right.left
      )
      have := @init_queue_empty
      grind (splits := 4) (ematch := 3)

theorem zero_phase (count : Nat) (s : PipeState) (h : Reachable count 0 s) (t : Nat)
    (ht : t < count) : s.phase t = .start ∨ s.phase t = .done := by
      refine idle_no_first count s ?_ t ht (s.phase t) ?_
      · apply idle_reachable <;> assumption
      · exact Eq.refl (s.phase t)

theorem idle_tile (count : Nat) (s : PipeState) (hs : Idle count s) : s.tile = 0 := by exact hs.2.1

theorem idle_inflight (count : Nat) (s : PipeState) (hs : Idle count s) (t : Nat) :
    (s.cta.queue t).inflight = [] := by
      have h_inst := idle_queue count s hs t
      simp only [h_inst]
      rfl

theorem idle_retired (count : Nat) (s : PipeState) (hs : Idle count s) (t : Nat) :
    (s.cta.queue t).retired = [] := by
      have h_inst := idle_queue count s hs t
      simp only [h_inst]
      rfl

theorem idle_records (count : Nat) (s : PipeState) (hs : Idle count s) :
    s.cta.records = [] := by
      (
        rw [PtxSim.Formal.Pipeline.idle_cta count s hs]
        (
          (
            have hs_1 := hs.left
            have hs_2 := hs.right.right
            have hs_3 := hs.right.left
          )
          first | assumption | rfl | contradiction
        )
      )

theorem zero_inflight (count : Nat) (s : PipeState) (h : Reachable count 0 s) (t : Nat) :
    (s.cta.queue t).inflight = [] := by exact idle_inflight count s (idle_reachable count s h) t

theorem zero_retired (count : Nat) (s : PipeState) (h : Reachable count 0 s) (t : Nat) :
    (s.cta.queue t).retired = [] := by exact idle_retired count s (idle_reachable count s h) t

theorem zero_records (count : Nat) (s : PipeState) (h : Reachable count 0 s) :
    s.cta.records = [] := by exact idle_records count s (idle_reachable count s h)

theorem zero_tile (count : Nat) (s : PipeState) (h : Reachable count 0 s) : s.tile = 0 := by exact idle_tile count s (idle_reachable count s h)

/-- With zero tiles, every thread goes straight from `start` to `done`. Nothing is copied. -/
theorem reachable_zero_tiles (count : Nat) (s : PipeState) (h : Reachable count 0 s)
    (t : Nat) (ht : t < count) :
    (s.phase t = .start ∨ s.phase t = .done) ∧ s.tile = 0 ∧
    (s.cta.queue t).inflight = [] ∧ (s.cta.queue t).retired = [] ∧ s.cta.records = [] := by exact ⟨zero_phase count s h t ht, zero_tile count s h, zero_inflight count s h t, zero_retired count s h t, zero_records count s h⟩

theorem idle_safe (count : Nat) (s : PipeState) (h : Idle count s) : Safe count 0 s := by
  have h_1 := h.left
  simp only [Safe] at *
  have hc0 := h.1 count
  have hc1 := h_1 count
  grind

theorem reachable_pos_safe (count tiles : Nat) (s : PipeState) (pos : 0 < tiles)
    (h : Reachable count tiles s) : Safe count tiles s := by exact inv_safe count tiles s (inv_reachable count tiles s pos h)

theorem reachable_empty_safe (count tiles : Nat) (s : PipeState) (empty : tiles = 0)
    (h : Reachable count tiles s) : Safe count tiles s := by
      subst empty
      exact idle_safe count s (idle_reachable count s h)

theorem safe_cases (count tiles : Nat) (s : PipeState) (empty : tiles = 0 → Safe count tiles s)
    (pos : 0 < tiles → Safe count tiles s) : Safe count tiles s := by
      (
        have := @load_after
        have := @after_not
        grind (splits := 4) (ematch := 3)
      )

theorem reachable_safe (count tiles : Nat) (s : PipeState) (h : Reachable count tiles s) :
    Safe count tiles s := by exact safe_cases count tiles s (fun a => reachable_empty_safe count tiles s a h) fun a => reachable_pos_safe count tiles s a h

/-- For every CTA size and tile count, also for zero tiles, no reachable state has a hazard. -/
theorem reachable_no_hazard (count tiles : Nat) :
    ∀ s, Reachable count tiles s → Safe count tiles s := by apply reachable_safe

theorem groups_shape (tiles u k : Nat) (p : Phase) :
    expectedGroups tiles u k p = [] ∨ expectedGroups tiles u k p = [[cell u k]] ∨
    expectedGroups tiles u k p = [[cell u k], [cell u (k + 1)]] ∨
    expectedGroups tiles u k p = [[cell u (k + 1)]] := by
      simp [expectedGroups]
      grind (splits := 4) (ematch := 3)

theorem mem_shape (g : List (List Nat)) (x a b : Nat)
    (hg : g = [] ∨ g = [[a]] ∨ g = [[a], [b]] ∨ g = [[b]]) (h : x ∈ g.flatten) :
    x = a ∨ x = b := by
      fun_induction List.flatten g <;> simp_all
      grind (splits := 4) (ematch := 3)

theorem expected_mem (tiles u k x : Nat) (p : Phase)
    (h : x ∈ (expectedGroups tiles u k p).flatten) : x = cell u k ∨ x = cell u (k + 1) := by exact mem_shape _ x _ _ (groups_shape tiles u k p) h

theorem cell_thread (t u k : Nat) (h : cell t k = cell u k) : u = t := by grind [cell]

theorem expected_own_cell (tiles t u k : Nat) (p : Phase)
    (h : cell t k ∈ (expectedGroups tiles u k p).flatten) : u = t := by
      have := @cell_thread
      have := @expected_mem
      have := @cell_next_ne
      grind (splits := 4) (ematch := 3)

theorem inflight_own (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t u : Nat)
    (hu : u < count) (h : cell t s.tile ∈ (s.cta.queue u).inflight) : u = t := by
      have := @inflight_eq
      grind [AsyncState.inflight, cell, expectedGroups, expected_own_cell]

theorem groups_of_start (tiles t k : Nat) (p : Phase) (hp : p = .start) :
    (expectedGroups tiles t k p).flatten = [] := by
      subst hp
      rfl

theorem start_empty (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (ht : t < count) (hp : s.phase t = .start) : (s.cta.queue t).inflight = [] := by
      (
        rw [PtxSim.Formal.Pipeline.inflight_eq count tiles s hs t ht]
        exact PtxSim.Formal.Pipeline.groups_of_start tiles t _ _ hp
      )

/-- The part of a thread that has not started yet is in nobody's queue. -/
theorem start_inflight (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s)
    (t u : Nat) (hu : u < count) (hp : s.phase t = .start) :
    cell t s.tile ∉ (s.cta.queue u).inflight := by
      intro h
      grind [PtxSim.Formal.Pipeline.inflight_own, PtxSim.Formal.Pipeline.start_empty]

theorem record_ready (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s)
    (r : RetiredCopy) (hr : r ∈ s.cta.records) : s.phase r.writer = .ready := by
      have hs_1 := hs.recorded
      grind (splits := 4) (ematch := 3)

theorem record_own (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (r : RetiredCopy) (hr : r ∈ s.cta.records) (h : r.addr = cell t s.tile) : r.writer = t := by induction t <;> try grind [cell, Inv, cases Inv, Nat.mod_lt]

theorem start_no_record (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (hp : s.phase t = .start) : ∀ r ∈ s.cta.records, r.addr ≠ cell t s.tile := by
      have := @record_ready
      grind [cell, record_own]

theorem inv_lt (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat) :
    t < s.cta.count ↔ t < count := by
      constructor
      · intro h
        induction count <;> try first | grind [PtxSim.Formal.Pipeline.Inv, cases PtxSim.Formal.Pipeline.Inv] | (simp_all []; done) | (simp_all []; omega)
      · intro h
        have h_inst := PtxSim.Formal.Pipeline.inflight_eq count tiles s hs t h
        induction t <;> try first | grind [PtxSim.Formal.Pipeline.AsyncState.inflight, PtxSim.Formal.Pipeline.expectedGroups, PtxSim.Formal.Pipeline.cell, PtxSim.Formal.Pipeline.Inv, cases PtxSim.Formal.Pipeline.Inv, Nat.mod_lt, List.flatten_cons] | (simp_all [PtxSim.Formal.Pipeline.AsyncState.inflight, PtxSim.Formal.Pipeline.expectedGroups, PtxSim.Formal.Pipeline.cell, List.flatten_cons]; done) | (simp_all [PtxSim.Formal.Pipeline.AsyncState.inflight, PtxSim.Formal.Pipeline.expectedGroups, PtxSim.Formal.Pipeline.cell, List.flatten_cons]; omega)

theorem read_clear_of (c : Cta) (u a : Nat) (h1 : ∀ t, t < c.count → a ∉ (c.queue t).inflight)
    (h2 : ∀ r ∈ c.records, r.addr ≠ a) : c.checkSmemRead u a = false := by
      simp only [check_clear_iff]
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

theorem start_inflight_all (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s)
    (t : Nat) (hp : s.phase t = .start) :
    ∀ u, u < s.cta.count → cell t s.tile ∉ (s.cta.queue u).inflight := by
      (
        intro u a
        exact start_inflight count tiles s hs t u ((inv_lt count tiles s hs u).1 a) hp
      )

theorem start_write_clear (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (hp : s.phase t = .start) : s.cta.checkSmemWrite t (cell t s.tile) = false := by exact read_clear_of _ t _ (start_inflight_all count tiles s hs t hp) (start_no_record count tiles s hs t hp)

theorem fetch_write_clear (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (ht : t < count) (hp : s.phase t = .fetch) :
    s.cta.checkSmemWrite t (cell t (s.tile + 1)) = false := by exact fetch_clear count tiles s hs t ht hp t

theorem runChecked_two (c c1 c2 : Cta) (o1 o2 : Op) (h1 : c.stepChecked o1 = some c1)
    (h2 : c1.stepChecked o2 = some c2) : c.runChecked [o1, o2] = some c2 := by simp [Cta.runChecked, h1, h2]

theorem issue_commit_accepted (c : Cta) (t a : Nat) (ht : t < c.count) :
    (c.step (.issue t a)).stepChecked (.commit t) =
      some ((c.step (.issue t a)).step (.commit t)) := by exact commit_accepted _ t ht

theorem issue_commit_checked (c : Cta) (t a : Nat) (ht : t < c.count)
    (clear : c.checkSmemWrite t a = false) : c.runChecked [.issue t a, .commit t] =
      some ((c.step (.issue t a)).step (.commit t)) := by exact runChecked_two c _ _ _ _ (issue_accepted c t a ht clear) (issue_commit_accepted c t a ht)

theorem prefetch_checked (c : Cta) (t k : Nat) (ht : t < c.count)
    (clear : c.checkSmemWrite t (cell t k) = false) :
    c.runChecked [.issue t (cell t k), .commit t] = some (prefetch c t k) := by exact issue_commit_checked c t _ ht clear

theorem pipeline_wait_valid (tiles k : Nat) :
    Cta.validWaitCount (if k + 1 < tiles then 1 else 0) = true := by grind [Cta.validWaitCount]

theorem pipeline_wait_le (tiles k : Nat) : (if k + 1 < tiles then 1 else 0) ≤ 7 := by grind

theorem pipeline_wait_checked (c : Cta) (t tiles k : Nat) (ht : t < c.count) :
    c.stepChecked (.wait t (if k + 1 < tiles then 1 else 0)) =
      some (c.step (.wait t (if k + 1 < tiles then 1 else 0))) := by exact wait_accepted c t _ (pipeline_wait_le tiles k) ht

/-- The simulator accepts every operation that a thread can issue next: both prefetches pass
`check_smem_write`, and the wait count is at most seven. -/
def WritesChecked (count tiles : Nat) (s : PipeState) : Prop :=
  (∀ t, t < count → s.phase t = .start → 0 < tiles →
    s.cta.checkSmemWrite t (cell t s.tile) = false ∧
    s.cta.runChecked [.issue t (cell t s.tile), .commit t] = some (prefetch s.cta t s.tile)) ∧
  (∀ t, t < count → s.phase t = .fetch → s.tile + 1 < tiles →
    s.cta.checkSmemWrite t (cell t (s.tile + 1)) = false ∧
    s.cta.runChecked [.issue t (cell t (s.tile + 1)), .commit t] =
      some (prefetch s.cta t (s.tile + 1))) ∧
  (∀ t, t < count → s.phase t = .wait →
    Cta.validWaitCount (if s.tile + 1 < tiles then 1 else 0) = true ∧
    s.cta.stepChecked (.wait t (if s.tile + 1 < tiles then 1 else 0)) =
      some (s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))))

theorem inv_live (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (ht : t < count) : t < s.cta.count := by
      (
        have h1 := inv_lt count tiles s hs t
        omega
      )

theorem inv_start_checked (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (ht : t < count) (hp : s.phase t = .start) :
    s.cta.runChecked [.issue t (cell t s.tile), .commit t] =
      some (prefetch s.cta t s.tile) := by exact prefetch_checked _ t _ (inv_live count tiles s hs t ht) (start_write_clear count tiles s hs t hp)

theorem inv_fetch_checked (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (ht : t < count) (hp : s.phase t = .fetch) :
    s.cta.runChecked [.issue t (cell t (s.tile + 1)), .commit t] =
      some (prefetch s.cta t (s.tile + 1)) := by exact prefetch_checked _ t _ (inv_live count tiles s hs t ht) (fetch_write_clear count tiles s hs t ht hp)

theorem inv_wait_checked (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (ht : t < count) :
    s.cta.stepChecked (.wait t (if s.tile + 1 < tiles then 1 else 0)) =
      some (s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))) := by exact pipeline_wait_checked _ t tiles _ (inv_live count tiles s hs t ht)

theorem writes_checked_intro (count tiles : Nat) (s : PipeState)
    (h1 : ∀ t, t < count → s.phase t = .start →
      s.cta.checkSmemWrite t (cell t s.tile) = false ∧
      s.cta.runChecked [.issue t (cell t s.tile), .commit t] = some (prefetch s.cta t s.tile))
    (h2 : ∀ t, t < count → s.phase t = .fetch →
      s.cta.checkSmemWrite t (cell t (s.tile + 1)) = false ∧
      s.cta.runChecked [.issue t (cell t (s.tile + 1)), .commit t] =
        some (prefetch s.cta t (s.tile + 1)))
    (h3 : ∀ t, t < count →
      s.cta.stepChecked (.wait t (if s.tile + 1 < tiles then 1 else 0)) =
        some (s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0)))) :
    WritesChecked count tiles s := by
      (
        unfold WritesChecked
        exact ⟨fun t a a1 a2 => h1 t a a1, fun t a a1 a2 => h2 t a a1, fun t a a1 => ⟨pipeline_wait_valid tiles _, h3 t a⟩⟩
      )

theorem inv_start_pair (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (ht : t < count) (hp : s.phase t = .start) :
    s.cta.checkSmemWrite t (cell t s.tile) = false ∧
    s.cta.runChecked [.issue t (cell t s.tile), .commit t] =
      some (prefetch s.cta t s.tile) := by exact ⟨start_write_clear count tiles s hs t hp, inv_start_checked count tiles s hs t ht hp⟩

theorem inv_fetch_pair (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) (t : Nat)
    (ht : t < count) (hp : s.phase t = .fetch) :
    s.cta.checkSmemWrite t (cell t (s.tile + 1)) = false ∧
    s.cta.runChecked [.issue t (cell t (s.tile + 1)), .commit t] =
      some (prefetch s.cta t (s.tile + 1)) := by exact ⟨fetch_write_clear count tiles s hs t ht hp, inv_fetch_checked count tiles s hs t ht hp⟩

theorem inv_all_start (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) :
    ∀ t, t < count → s.phase t = .start →
      s.cta.checkSmemWrite t (cell t s.tile) = false ∧
      s.cta.runChecked [.issue t (cell t s.tile), .commit t] =
        some (prefetch s.cta t s.tile) := by apply inv_start_pair <;> assumption

theorem inv_all_fetch (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) :
    ∀ t, t < count → s.phase t = .fetch →
      s.cta.checkSmemWrite t (cell t (s.tile + 1)) = false ∧
      s.cta.runChecked [.issue t (cell t (s.tile + 1)), .commit t] =
        some (prefetch s.cta t (s.tile + 1)) := by apply inv_fetch_pair <;> assumption

theorem inv_all_wait (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) :
    ∀ t, t < count →
      s.cta.stepChecked (.wait t (if s.tile + 1 < tiles then 1 else 0)) =
        some (s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))) := by apply inv_wait_checked <;> assumption

theorem inv_writes_checked (count tiles : Nat) (s : PipeState) (hs : Inv count tiles s) :
    WritesChecked count tiles s := by exact writes_checked_intro count tiles s (fun t a a1 => ⟨(inv_all_start count tiles s hs t a a1).1, (inv_all_start count tiles s hs t a a1).2⟩) (fun t a a1 => ⟨(inv_all_fetch count tiles s hs t a a1).1, (inv_all_fetch count tiles s hs t a a1).2⟩) (inv_all_wait count tiles s hs)

theorem idle_writes_checked (count : Nat) (s : PipeState) (hs : Idle count s) :
    WritesChecked count 0 s := by
      have hs_1 := hs.left
      simp only [WritesChecked] at *
      have hc0 := hs.1 count
      have hc1 := hs_1 count
      grind

theorem reachable_pos_writes (count tiles : Nat) (s : PipeState) (pos : 0 < tiles)
    (h : Reachable count tiles s) : WritesChecked count tiles s := by exact inv_writes_checked count tiles s (inv_reachable count tiles s pos h)

theorem reachable_empty_writes (count tiles : Nat) (s : PipeState) (empty : tiles = 0)
    (h : Reachable count tiles s) : WritesChecked count tiles s := by
      subst empty
      exact idle_writes_checked count s (idle_reachable count s h)

theorem writes_cases (count tiles : Nat) (s : PipeState)
    (empty : tiles = 0 → WritesChecked count tiles s)
    (pos : 0 < tiles → WritesChecked count tiles s) : WritesChecked count tiles s := by grind (splits := 4) (ematch := 3)

theorem reachable_writes (count tiles : Nat) (s : PipeState) (h : Reachable count tiles s) :
    WritesChecked count tiles s := by exact writes_cases count tiles s (fun a => reachable_empty_writes count tiles s a h) fun a => reachable_pos_writes count tiles s a h

/-- In every reachable state, for any number of threads and tiles, no enabled prefetch or
wait is rejected. -/
theorem reachable_writes_checked (count tiles : Nat) :
    ∀ s, Reachable count tiles s → WritesChecked count tiles s := by apply reachable_writes

/-- The shared-memory operations behind a pipeline step: a prefetch, a wait, a barrier or none. -/
inductive StepOps (tiles : Nat) (s : PipeState) : List Op → Prop where
  | prefetch (t k : Nat) : StepOps tiles s [.issue t (cell t k), .commit t]
  | wait (t : Nat) : StepOps tiles s [.wait t (if s.tile + 1 < tiles then 1 else 0)]
  | barrier : StepOps tiles s [.syncThreads]
  | silent : StepOps tiles s []

theorem barrier_checked (c : Cta) : c.runChecked [.syncThreads] = some (c.step .syncThreads) := by rfl

theorem ops_intro (tiles : Nat) (s : PipeState) (c : Cta) (ops : List Op)
    (h1 : StepOps tiles s ops) (h2 : s.cta.runChecked ops = some c) :
    ∃ ops, StepOps tiles s ops ∧ s.cta.runChecked ops = some c := by exact ⟨ops, h1, h2⟩

theorem ops_prefetch (tiles : Nat) (s : PipeState) (t k : Nat) (c : Cta)
    (h : s.cta.runChecked [.issue t (cell t k), .commit t] = some c) :
    ∃ ops, StepOps tiles s ops ∧ s.cta.runChecked ops = some c := by exact Exists.intro _ (And.intro (StepOps.prefetch _ _) h)

theorem ops_wait (tiles : Nat) (s : PipeState) (t : Nat) (c : Cta)
    (h : s.cta.stepChecked (.wait t (if s.tile + 1 < tiles then 1 else 0)) = some c) :
    ∃ ops, StepOps tiles s ops ∧ s.cta.runChecked ops = some c := by
      refine ops_intro tiles s c [Op.wait t (if s.tile + 1 < tiles then 1 else 0)] ?_ (runChecked_single s.cta c (Op.wait t (if s.tile + 1 < tiles then 1 else 0)) h)
      apply StepOps.wait

theorem stepOps_barrier (tiles : Nat) (s : PipeState) : StepOps tiles s [.syncThreads] := by solve_by_elim (maxDepth := 8) [StepOps.prefetch, StepOps.wait, StepOps.barrier, StepOps.silent]

theorem stepOps_silent (tiles : Nat) (s : PipeState) : StepOps tiles s [] := by solve_by_elim (maxDepth := 8) [StepOps.prefetch, StepOps.wait, StepOps.barrier, StepOps.silent]

theorem runChecked_nil (c : Cta) : c.runChecked [] = some c := by simp [Cta.runChecked]

theorem ops_barrier (tiles : Nat) (s : PipeState) :
    ∃ ops, StepOps tiles s ops ∧ s.cta.runChecked ops = some (s.cta.step .syncThreads) := by exact ⟨_, stepOps_barrier tiles s, barrier_checked _⟩

theorem ops_silent (tiles : Nat) (s : PipeState) :
    ∃ ops, StepOps tiles s ops ∧ s.cta.runChecked ops = some s.cta := by exact ⟨_, stepOps_silent tiles s, runChecked_nil _⟩

theorem ops_first (count tiles : Nat) (s : PipeState) (hw : WritesChecked count tiles s) (t : Nat)
    (ht : t < count) (hp : s.phase t = .start) (pos : 0 < tiles) :
    ∃ ops, StepOps tiles s ops ∧
      s.cta.runChecked ops = some (prefetch s.cta t s.tile) := by
        have hw_1 := fun t a a_1 a_2 => (hw.left t a a_1 a_2).right
        have h_inst := hw_1 t ht hp pos
        apply ops_prefetch <;> assumption

theorem ops_next (count tiles : Nat) (s : PipeState) (hw : WritesChecked count tiles s) (t : Nat)
    (ht : t < count) (hp : s.phase t = .fetch) (more : s.tile + 1 < tiles) :
    ∃ ops, StepOps tiles s ops ∧
      s.cta.runChecked ops = some (prefetch s.cta t (s.tile + 1)) := by
        have hw_2 := fun t a a_1 a_2 => (hw.right.left t a a_1 a_2).right
        exact ops_prefetch _ _ _ _ _ (hw_2 _ ht hp more)

theorem writes_wait (count tiles : Nat) (s : PipeState) (hw : WritesChecked count tiles s)
    (t : Nat) (ht : t < count) (hp : s.phase t = .wait) :
    s.cta.stepChecked (.wait t (if s.tile + 1 < tiles then 1 else 0)) =
      some (s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))) := by
        have hw_3 := fun t a a_1 => (hw.right.right t a a_1).right
        exact hw_3 t ht hp

theorem ops_current (count tiles : Nat) (s : PipeState) (hw : WritesChecked count tiles s)
    (t : Nat) (ht : t < count) (hp : s.phase t = .wait) :
    ∃ ops, StepOps tiles s ops ∧ s.cta.runChecked ops =
      some (s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))) := by exact ops_wait tiles s t _ (writes_wait count tiles s hw t ht hp)

/-- The simulator can take the CTA of `s` to `c` with the operations of one pipeline step. -/
def RunsTo (tiles : Nat) (s : PipeState) (c : Cta) : Prop :=
  ∃ ops, StepOps tiles s ops ∧ s.cta.runChecked ops = some c

theorem runsTo_first (count tiles : Nat) (s : PipeState) (hw : WritesChecked count tiles s) (t : Nat)
    (ht : t < count) (hp : s.phase t = .start) (more : 0 < tiles) :
    RunsTo tiles s (prefetch s.cta t s.tile) := by
      (
        unfold RunsTo
        exact ops_first count tiles s hw t ht hp more
      )

theorem runsTo_next (count tiles : Nat) (s : PipeState) (hw : WritesChecked count tiles s) (t : Nat)
    (ht : t < count) (hp : s.phase t = .fetch) (more : s.tile + 1 < tiles) :
    RunsTo tiles s (prefetch s.cta t (s.tile + 1)) := by
      (
        unfold RunsTo
        exact ops_next count tiles s hw t ht hp more
      )

theorem runsTo_current (count tiles : Nat) (s : PipeState) (hw : WritesChecked count tiles s) :
    ∀ t, t < count → s.phase t = .wait →
      RunsTo tiles s (s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))) := by apply ops_current <;> assumption

theorem runsTo_barrier (tiles : Nat) (s : PipeState) :
    RunsTo tiles s (s.cta.step .syncThreads) := by
      (
        unfold RunsTo
        exact ops_barrier tiles s
      )

theorem runsTo_silent (tiles : Nat) (s : PipeState) : RunsTo tiles s s.cta := by
  (
    unfold RunsTo
    exact ops_silent tiles s
  )

/-- What holds after every kind of effect on the CTA holds after a pipeline step. -/
theorem step_effect (count tiles k : Nat) (s : PipeState) (f : Nat → Phase) (c : Cta) (P : Cta → Prop)
    (h : Step count tiles s ⟨f, k, c⟩)
    (h1 : ∀ t, t < count → s.phase t = .start → 0 < tiles → P (prefetch s.cta t s.tile))
    (h2 : ∀ t, t < count → s.phase t = .fetch → s.tile + 1 < tiles →
      P (prefetch s.cta t (s.tile + 1)))
    (h3 : ∀ t, t < count → s.phase t = .wait →
      P (s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))))
    (h4 : P (s.cta.step .syncThreads)) (h5 : P s.cta) : P c := by cases h <;> (simp_all; done)

/-- If every kind of effect on the CTA is possible, the effect of the whole step is. -/
theorem runsTo_effect (count tiles k : Nat) (s : PipeState) (f : Nat → Phase) (c : Cta)
    (h : Step count tiles s ⟨f, k, c⟩)
    (h1 : ∀ t, t < count → s.phase t = .start → 0 < tiles → RunsTo tiles s (prefetch s.cta t s.tile))
    (h2 : ∀ t, t < count → s.phase t = .fetch → s.tile + 1 < tiles →
      RunsTo tiles s (prefetch s.cta t (s.tile + 1)))
    (h3 : ∀ t, t < count → s.phase t = .wait →
      RunsTo tiles s (s.cta.step (.wait t (if s.tile + 1 < tiles then 1 else 0))))
    (h4 : RunsTo tiles s (s.cta.step .syncThreads)) (h5 : RunsTo tiles s s.cta) : RunsTo tiles s c := by apply step_effect <;> assumption

theorem runsTo_all_first (count tiles : Nat) (s : PipeState) (hw : WritesChecked count tiles s) :
    ∀ t, t < count → s.phase t = .start → 0 < tiles →
      RunsTo tiles s (prefetch s.cta t s.tile) := by apply runsTo_first <;> assumption

theorem runsTo_all_next (count tiles : Nat) (s : PipeState) (hw : WritesChecked count tiles s) :
    ∀ t, t < count → s.phase t = .fetch → s.tile + 1 < tiles →
      RunsTo tiles s (prefetch s.cta t (s.tile + 1)) := by apply runsTo_next <;> assumption

theorem step_runsTo_at (count tiles k : Nat) (s : PipeState) (f : Nat → Phase) (c : Cta)
    (hw : WritesChecked count tiles s) (h : Step count tiles s ⟨f, k, c⟩) :
    RunsTo tiles s c := by exact runsTo_effect count tiles k s f c h (runsTo_all_first count tiles s hw) (runsTo_all_next count tiles s hw) (runsTo_current count tiles s hw) (runsTo_barrier tiles s) (runsTo_silent tiles s)

theorem step_runsTo (count tiles : Nat) (s s' : PipeState) (hw : WritesChecked count tiles s)
    (h : Step count tiles s s') : RunsTo tiles s s'.cta := by exact step_runsTo_at count tiles _ s _ _ hw h

theorem step_runs_checked (count tiles : Nat) (s s' : PipeState)
    (hw : WritesChecked count tiles s) (h : Step count tiles s s') :
    ∃ ops, StepOps tiles s ops ∧ s.cta.runChecked ops = some s'.cta := by
      (
        obtain ⟨ops, hw1, hw2⟩ := step_runsTo count tiles s s' hw h
        exact ⟨ops, hw1, hw2⟩
      )

/-- Every pipeline step from a reachable state runs under the checks without an exception. -/
theorem reachable_step_checked (count tiles : Nat) (s s' : PipeState)
    (hs : Reachable count tiles s) (h : Step count tiles s s') :
    ∃ ops, StepOps tiles s ops ∧ s.cta.runChecked ops = some s'.cta := by exact step_runs_checked count tiles s s' (reachable_writes_checked count tiles s hs) h

theorem run_checked_trans (c c' c'' : Cta) (xs ys : List Op) (h : c.runChecked xs = some c')
    (h' : c'.runChecked ys = some c'') : c.runChecked (xs ++ ys) = some c'' := by fun_induction Cta.runChecked c xs <;> simp_all [Cta.runChecked]

theorem run_checked_join (c c' c'' : Cta) (h : ∃ ops, c.runChecked ops = some c')
    (h' : ∃ ops, c'.runChecked ops = some c'') : ∃ ops, c.runChecked ops = some c'' := by
      (
        obtain ⟨ops, h1⟩ := h
        obtain ⟨ops1, h'1⟩ := h'
        exact ⟨_, run_checked_trans c c' c'' ops ops1 h1 h'1⟩
      )

theorem reachable_step_run (count tiles : Nat) (s s' : PipeState)
    (hs : Reachable count tiles s) (h : Step count tiles s s') :
    ∃ ops, s.cta.runChecked ops = some s'.cta := by
      (
        obtain ⟨ops, hw, hw1⟩ := reachable_step_checked count tiles s s' hs h
        exact ⟨ops, hw1⟩
      )

theorem reachable_run_next (count tiles : Nat) (s s' : PipeState)
    (hs : Reachable count tiles s) (h : Step count tiles s s')
    (ih : ∃ ops, (Cta.init count).runChecked ops = some s.cta) :
    ∃ ops, (Cta.init count).runChecked ops = some s'.cta := by
      (
        obtain ⟨ops, h1⟩ := ih
        exact run_checked_join _ _ _ ⟨ops, h1⟩ (reachable_step_run count tiles s s' hs h)
      )

/-- The simulator can bring a fresh CTA into the state `c`. -/
def Runnable (count : Nat) (c : Cta) : Prop :=
  ∃ ops, (Cta.init count).runChecked ops = some c

theorem runnable_init (count : Nat) : Runnable count (Cta.init count) := by
  (
    unfold Runnable
    exact ⟨_, runChecked_nil _⟩
  )

theorem runnable_step (count tiles : Nat) (s s' : PipeState) (hs : Reachable count tiles s)
    (h : Step count tiles s s') (ih : Runnable count s.cta) : Runnable count s'.cta := by
      (
        obtain ⟨ops, h1⟩ := ih
        unfold Runnable
        exact reachable_run_next count tiles s s' hs h ⟨ops, h1⟩
      )

theorem reachable_runnable (count tiles : Nat) (s : PipeState) (h : Reachable count tiles s) :
    Runnable count s.cta := by
      have := @PtxSim.Formal.Pipeline.runnable_init
      induction h <;> try first | grind | (simp_all; done) | (simp_all; omega)
      apply PtxSim.Formal.Pipeline.runnable_step <;> assumption

/-- Every reachable state is the result of one checked run from the initial CTA. -/
theorem reachable_run_checked (count tiles : Nat) (s : PipeState)
    (hs : Reachable count tiles s) :
    ∃ ops, (Cta.init count).runChecked ops = some s.cta := by
      (
        obtain ⟨ops, hw⟩ := reachable_runnable count tiles s hs
        exact ⟨ops, hw⟩
      )

/-! ## Warp collectives with a strict active mask -/

def activeCount (count w : Nat) : Nat := min (count - 32 * w) 32
def activeMask (count w : Nat) : Nat := 2 ^ activeCount count w - 1

/-- A mask is accepted only if it has no bit outside the active lanes. -/
def accepts (count w mask : Nat) : Prop := mask &&& activeMask count w = mask

theorem activeMask_testBit (count w lane : Nat) :
    (activeMask count w).testBit lane = decide (lane < activeCount count w) := by exact Nat.testBit_two_pow_sub_one _ lane

theorem lane_active_iff (count w lane : Nat) :
    lane < activeCount count w ↔ lane < 32 ∧ 32 * w + lane < count := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · grind [activeCount]
        · grind [activeCount]
      · rw [activeCount]
        omega

/-- The active mask holds exactly the live lanes of the warp. -/
theorem activeMask_exact (count w lane : Nat) :
    (activeMask count w).testBit lane = true ↔ lane < 32 ∧ 32 * w + lane < count := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · have := @activeMask_testBit
          have := @lane_active_iff
          grind (splits := 4) (ematch := 3)
        · induction w <;> simp_all [activeMask]
          · grind [activeCount]
          · simp_all [lane_active_iff]
      · simp_all [lane_active_iff, activeMask_testBit]

/-- Every existing warp has at least one live lane. -/
theorem warp_has_live_lane (count w : Nat) (h1 : 1 ≤ count) (h2 : count ≤ 1024)
    (hw : w < (count + 31) / 32) : 1 ≤ activeCount count w ∧ w < 32 := by
      refine ⟨?_, ?_⟩
      · rw [activeCount]
        omega
      · omega

theorem bit_of_and_eq (m a lane : Nat) (h : m &&& a = m) (hl : m.testBit lane = true) :
    a.testBit lane = true := by grind (splits := 4) (ematch := 3)

theorem and_bit_eq (m a lane : Nat) (h : m.testBit lane = true → a.testBit lane = true) :
    (m &&& a).testBit lane = m.testBit lane := by grind (splits := 4) (ematch := 3)

theorem and_eq_of_bits (m a : Nat)
    (h : ∀ lane, m.testBit lane = true → a.testBit lane = true) : m &&& a = m := by exact Nat.eq_of_testBit_eq fun i => and_bit_eq m a i (h i)

theorem accepts_iff (count w mask : Nat) :
    accepts count w mask ↔
      ∀ lane, mask.testBit lane = true → (activeMask count w).testBit lane = true := by
        constructor
        · intro h
          intro lane
          apply bit_of_and_eq <;> assumption
        · apply and_eq_of_bits

theorem accepted_lane_active (count w mask lane : Nat) (h : accepts count w mask)
    (hl : mask.testBit lane = true) : (activeMask count w).testBit lane = true := by exact (accepts_iff count w mask).1 h lane hl

/-- An accepted mask never waits for a lane that does not exist. -/
theorem accepted_lanes_are_live (count w mask lane : Nat) (h : accepts count w mask)
    (hl : mask.testBit lane = true) : lane < 32 ∧ 32 * w + lane < count := by exact (activeMask_exact count w lane).1 (accepted_lane_active count w mask lane h hl)

theorem allLanes_bit (lane : Nat) (h : lane < 32) : allLanes.testBit lane = true := by
  rw [allLanes_testBit]
  grind (splits := 4) (ematch := 3)

theorem allLanes_bit_lt (lane : Nat) (h : allLanes.testBit lane = true) : lane < 32 := by simp_all [allLanes_testBit]

theorem lane_active (count w lane : Nat) (h : lane < 32) (live : 32 * w + lane < count) :
    (activeMask count w).testBit lane = true := by exact (activeMask_exact count w lane).2 ⟨h, live⟩

theorem full_mask_lane_live (count w lane : Nat) (h : accepts count w allLanes)
    (hl : lane < 32) : 32 * w + lane < count := by exact (accepted_lanes_are_live count w _ lane h (allLanes_bit lane hl)).2

theorem full_mask_accepted (count w : Nat) (h : ∀ lane, lane < 32 → 32 * w + lane < count) :
    accepts count w allLanes := by
      (
        rw [PtxSim.Formal.Pipeline.accepts_iff count w _]
        intro lane a
        exact PtxSim.Formal.Pipeline.lane_active count w lane (PtxSim.Formal.Pipeline.allLanes_bit_lt lane a) (h lane (PtxSim.Formal.Pipeline.allLanes_bit_lt lane a))
      )

theorem full_mask_iff (count w : Nat) :
    accepts count w allLanes ↔ ∀ lane, lane < 32 → 32 * w + lane < count := by
      constructor
      · intro h
        intro lane
        apply full_mask_lane_live <;> assumption
      · apply full_mask_accepted

theorem last_lane_live (count w : Nat) (h : ∀ lane, lane < 32 → 32 * w + lane < count) :
    32 * w + 31 < count := by exact h _ (by omega)

theorem all_lanes_live_iff (count w : Nat) :
    (∀ lane, lane < 32 → 32 * w + lane < count) ↔ 32 * w + 32 ≤ count := by
      constructor
      · apply last_lane_live
      · omega

/-- The default mask of all 32 lanes is accepted exactly on a full warp. -/
theorem full_mask_needs_full_warp (count w : Nat) :
    accepts count w allLanes ↔ 32 * w + 32 ≤ count := by simp only [full_mask_iff, all_lanes_live_iff]

/-- One collective in progress. `arrivals` lists the lane and kind of each caller. -/
structure Rendezvous where
  mask : Nat
  kind : Nat
  waiting : Nat
  arrivals : List (Nat × Nat)

/-- The first caller fixes the kind. Callers outside the mask or of another kind are rejected. -/
inductive Arrives (count w mask : Nat) : Rendezvous → Prop where
  | opened (kind : Nat) (h : accepts count w mask) : Arrives count w mask ⟨mask, kind, 0, []⟩
  | arrive (s : Rendezvous) (lane kind : Nat) (hs : Arrives count w mask s)
      (inside : mask.testBit lane = true) (sameKind : s.waiting = 0 ∨ s.kind = kind) :
      Arrives count w mask ⟨mask, kind, s.waiting ||| 2 ^ lane, (lane, kind) :: s.arrivals⟩

/-- Waiting bits, arrivals and the agreed kind stay consistent. -/
theorem arrives_inv (count w mask : Nat) (s : Rendezvous) (h : Arrives count w mask s) :
    accepts count w mask ∧ s.mask = mask ∧ (∀ a ∈ s.arrivals, a.2 = s.kind) ∧
    (∀ lane, s.waiting.testBit lane = true → (lane, s.kind) ∈ s.arrivals) ∧
    (s.waiting = 0 → s.arrivals = []) := by
      refine ⟨?_, ?_⟩
      · induction h <;> try first | grind [PtxSim.Formal.Pipeline.accepts, PtxSim.Formal.Pipeline.activeMask, PtxSim.Formal.Pipeline.activeCount, PtxSim.Formal.Pipeline.Arrives, cases PtxSim.Formal.Pipeline.Arrives] | (simp_all [PtxSim.Formal.Pipeline.accepts, PtxSim.Formal.Pipeline.activeMask, PtxSim.Formal.Pipeline.activeCount]; done) | (simp_all [PtxSim.Formal.Pipeline.accepts, PtxSim.Formal.Pipeline.activeMask, PtxSim.Formal.Pipeline.activeCount]; omega)
      · refine ⟨?_, ?_⟩
        · induction h <;> try first | grind [PtxSim.Formal.Pipeline.Arrives, cases PtxSim.Formal.Pipeline.Arrives] | (simp_all []; done) | (simp_all []; omega)
        · refine ⟨?_, ?_⟩
          · intro x
            intro h1
            induction h generalizing x <;> try first | grind [PtxSim.Formal.Pipeline.Arrives, cases PtxSim.Formal.Pipeline.Arrives] | (simp_all []; done) | (simp_all []; omega)
          · refine ⟨?_, ?_⟩
            · intro lane
              intro h1
              induction h generalizing lane <;> try first | grind [PtxSim.Formal.Pipeline.Arrives, cases PtxSim.Formal.Pipeline.Arrives] | (simp_all []; done) | (simp_all []; omega)
            · intro h1
              induction h <;> try first | grind [PtxSim.Formal.Pipeline.Arrives, cases PtxSim.Formal.Pipeline.Arrives] | (simp_all []; done) | (simp_all []; omega)

theorem arrived_of_complete (count w mask : Nat) (s : Rendezvous)
    (h : Arrives count w mask s) (complete : s.waiting = s.mask) (lane : Nat)
    (hl : mask.testBit lane = true) : (lane, s.kind) ∈ s.arrivals := by
      have h_inst := arrives_inv count w mask s h
      grind (splits := 4) (ematch := 3)

theorem arrives_accepts (count w mask : Nat) (s : Rendezvous) (h : Arrives count w mask s) :
    accepts count w mask := by exact (arrives_inv count w mask s h).1

theorem complete_lane_live (count w mask : Nat) (s : Rendezvous)
    (h : Arrives count w mask s) (lane : Nat) (hl : mask.testBit lane = true) :
    lane < 32 ∧ 32 * w + lane < count := by exact ⟨(accepted_lanes_are_live count w mask lane (arrives_accepts count w mask s h) hl).1, (accepted_lanes_are_live count w mask lane (arrives_accepts count w mask s h) hl).2⟩

/-- When a collective completes, each lane of its mask is a live thread that arrived with
the agreed kind, and nobody arrived with another one. -/
theorem rendezvous_complete (count w mask : Nat) (s : Rendezvous) (h : Arrives count w mask s)
    (complete : s.waiting = s.mask) :
    (∀ lane, mask.testBit lane = true →
      lane < 32 ∧ 32 * w + lane < count ∧ (lane, s.kind) ∈ s.arrivals) ∧
    ∀ a ∈ s.arrivals, a.2 = s.kind := by exact ⟨fun lane a => ⟨(complete_lane_live count w mask s h lane a).1, (complete_lane_live count w mask s h lane a).2, arrived_of_complete count w mask s h complete lane a⟩, (arrives_inv count w mask s h).2.2.1⟩

end PtxSim.Formal.Pipeline
