-- SPDX-License-Identifier: MIT
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! PASTree verification and SpecInfer. Rational probabilities describe the
ideal sampling law, separately from the finite-precision boundary analysis. -/
namespace TundraAudit.Pastree

section Ancestry

lemma propagate (P : ℕ → Prop) (hz : P 0) (hs : ∀ i, P i → P (i+1)) (n : ℕ) : P n := by apply Nat.rec <;> assumption

def Forever (P : ℕ → Prop) := ∀ f, P f

lemma inductive_invariant (P : ℕ → Prop) (hz : P 0) (hs : ∀ i, P i → P (i+1)) :
    Forever P := by apply TundraAudit.Pastree.propagate <;> assumption

/-! Depth-major emission and the uint32 ancestor recurrence. -/
structure Plan where
  n : ℕ
  parent : ℕ → ℤ
  depth : ℕ → ℕ
  ids : ℕ → ℕ
  masks : ℕ → ℕ
  size : 1 ≤ n ∧ n ≤ 32
  root : parent 0 = -1 ∧ depth 0 = 0 ∧ masks 0 = 1
  edge : ∀ i, 0 < i → i < n → 0 ≤ parent i ∧ parent i < i
  level : ∀ i, 0 < i → i < n → depth i = depth (parent i).toNat + 1 ∧ depth i ≤ 15
  build : ∀ i, 0 < i → i < n → masks i = masks (parent i).toNat ||| 2^i

attribute [local grind →] Plan.edge Plan.build
attribute [local grind .] Plan.root

theorem treePlan_bytes : 4 + 32*4 + 32*1 + 32*1 + 32*4 = 324 := by rfl

/-- Stable bucket ranks. Within a depth bucket the raw index breaks ties. -/
@[local grind] def Canonical (d old_to_new : ℕ → ℕ) (n : ℕ) :=
  ∀ i j, i < n → j < n →
    (old_to_new i < old_to_new j ↔ d i < d j ∨ d i = d j ∧ i < j)

theorem depth_major (d old_to_new : ℕ → ℕ) (n i j : ℕ) (hc : Canonical d old_to_new n)
    (hi : i < n) (hj : j < n) (hr : old_to_new i ≤ old_to_new j) : d i ≤ d j := by
      have hc_1 := by unfold TundraAudit.Pastree.Canonical at hc; exact hc
      grind

theorem parent_remap (d old_to_new : ℕ → ℕ) (n i j : ℕ) (hc : Canonical d old_to_new n)
    (hi : i < n) (hj : j < n) (h : d j = d i + 1) : old_to_new i < old_to_new j := by
      have hc_1 := by unfold TundraAudit.Pastree.Canonical at hc; exact hc
      aesop (add safe TundraAudit.Pastree.depth_major)

/-- A concrete reindexing must also land in the active array. The rank
comparison above specifies both the depth buckets and the stable tie order. -/
structure DepthOrder (d : ℕ → ℕ) (n : ℕ) where
  old_to_new : ℕ → ℕ
  in_bounds : ∀ i, i < n → old_to_new i < n
  stable : Canonical d old_to_new n

theorem canonical_injective (d old_to_new : ℕ → ℕ) (n i j : ℕ) (hc : Canonical d old_to_new n)
    (hi : i < n) (hj : j < n) (he : old_to_new i = old_to_new j) : i = j := by
      have hc_1 := by unfold TundraAudit.Pastree.Canonical at hc; exact hc
      have hc0 := hc_1 i i hi hi
      have hc1 := hc_1 i j hi hj
      have hc2 := hc_1 j i hj hi
      have hc3 := hc_1 j j hj hj
      grind

@[local grind =] lemma insert_bit (m i j : ℕ) :
    (m ||| 2^i).testBit j = true ↔ m.testBit j = true ∨ i = j := by simp [Nat.testBit_two_pow]

@[local simp] lemma pow_bit (i j : ℕ) : (2^i : ℕ).testBit j = true ↔ i = j := by simp [Nat.testBit_two_pow]

@[local simp] lemma root_bit (j : ℕ) : (1 : ℕ).testBit j = true ↔ 0 = j := by
  simpa only [pow_zero] using pow_bit 0 j

@[local simp] def Bit (m : ℕ → ℕ) (i j : ℕ) := (m i).testBit j = true
@[local grind] def RowOK (m : ℕ → ℕ) (i : ℕ) :=
  Bit m i 0 ∧ Bit m i i ∧ (∀ j, Bit m i j → j ≤ i) ∧
  ∀ j k, Bit m i j → Bit m j k → Bit m i k

lemma root_iff (m : ℕ → ℕ) (h : m 0 = 1) (j : ℕ) : Bit m 0 j ↔ 0 = j := by
  simp only [Bit, h, root_bit]

lemma only_self (m : ℕ → ℕ) (h : ∀ j, Bit m 0 j ↔ 0 = j) : RowOK m 0 := by
  simp only [TundraAudit.Pastree.RowOK] at *
  have hc0 := h 0
  grind

lemma root_ok (m : ℕ → ℕ) (h : m 0 = 1) : RowOK m 0 := by aesop (add safe TundraAudit.Pastree.only_self)

lemma extend_row (m : ℕ → ℕ) (i p : ℕ) (hp : p < i) (ih : RowOK m p)
    (he : ∀ j, Bit m i j ↔ Bit m p j ∨ i = j) : RowOK m i := by
      (
        have ih_1 := ih.left
        have ih_2 := ih.right.left
        have ih_3 := ih.right.right.left
        have ih_4 := ih.right.right.right
      )
      have hc0 := he 0
      have hc1 := he p
      have hc2 := ih_3 0 ih_1
      have hc3 := ih_3 p ih_2
      have hc4 := ih_4 0 0 ih_1
      have hc5 := ih_4 0 p ih_1
      have hc6 := ih_4 p 0 ih_2 ih_1
      have hc7 := ih_4 p p ih_2 ih_2
      have hc8 := ih_4 i 0
      have hc9 := ih_4 i p
      first | linarith | nlinarith | grind

lemma bit_equation (m : ℕ → ℕ) (i p : ℕ) (he : m i = m p ||| 2^i) (j : ℕ) :
    Bit m i j ↔ Bit m p j ∨ i = j := by
  simp only [Bit, he, insert_bit]

def Extends (m : ℕ → ℕ) (i p : ℕ) := ∀ j, Bit m i j ↔ Bit m p j ∨ i = j

lemma mask_extends (m : ℕ → ℕ) (i p : ℕ) (he : m i = m p ||| 2^i) :
    Extends m i p := by apply TundraAudit.Pastree.bit_equation; assumption

@[local grind →] lemma extend_ok (m : ℕ → ℕ) (i p : ℕ) (hp : p < i) (ih : RowOK m p) (e : Extends m i p) :
    RowOK m i := by
      have e_4 := by unfold TundraAudit.Pastree.Extends at e; exact e
      apply TundraAudit.Pastree.extend_row <;> assumption

attribute [local aesop safe forward] mask_extends extend_ok

@[local grind →] lemma build_row (m : ℕ → ℕ) (i p : ℕ) (hp : p < i) (ih : RowOK m p)
    (he : m i = m p ||| 2^i) : RowOK m i := by
      (
        have ih_1 := ih.left
        have ih_2 := ih.right.left
        have ih_3 := ih.right.right.right
        have ih_4 := ih.right.right.left
      )
      aesop (add safe TundraAudit.Pastree.mask_extends)

@[local grind] def Rows (m : ℕ → ℕ) (n : ℕ) := ∀ i, i < n → RowOK m i

lemma rows_zero (t : Plan) : Rows t.masks 0 := by
  (
    have t_1 := t.root.right.right
    have t_2 := t.build
    have t_3 := t.size.left
    have t_4 := t.size.right
    have t_5 := t.root.left
    have t_6 := t.root.right.left
    have t_7 := t.edge
    have t_8 := fun i a a_1 => (t.edge i a a_1).left
    have t_9 := fun i a a_1 => (t.edge i a a_1).right
    have t_10 := t.level
    have t_11 := fun i a a_1 => (t.level i a a_1).left
    have t_12 := fun i a a_1 => (t.level i a a_1).right
  )
  cases t
  simp only at *
  grind

lemma parent_before (t : Plan) (n : ℕ) (hn : n < t.n) (hz : 0 < n) :
    (t.parent n).toNat < n := by
      have t_2 := t.edge
      norm_num [*]

lemma earlier (t : Plan) (n : ℕ) (hn : n < t.n) (hz : 0 < n) (ih : Rows t.masks n) :
    RowOK t.masks (t.parent n).toNat := by
      (
        have ih_1 := fun i a => (ih i a).left
        have ih_2 := fun i a => (ih i a).right.left
        have ih_3 := fun i a => (ih i a).right.right.right
        have t_4 := t.edge
        have t_5 := t.level
        have ih_6 := by unfold TundraAudit.Pastree.Rows at ih; exact ih
        have ih_7 := fun i a => (ih i a).right.right.left
        have t_8 := t.build
        have t_9 := t.root.left
        have t_10 := t.root.right.right
        have t_11 := fun i a a_1 => (t.edge i a a_1).left
        have t_12 := fun i a a_1 => (t.edge i a a_1).right
        have t_13 := fun i a a_1 => (t.level i a a_1).left
        have t_14 := t.size.left
        have t_15 := t.size.right
        have t_16 := t.root.right.left
        have t_17 := fun i a a_1 => (t.level i a a_1).right
      )
      aesop (add safe TundraAudit.Pastree.parent_before)

lemma from_parent (t : Plan) (n : ℕ) (hp : (t.parent n).toNat < n)
    (ih : RowOK t.masks (t.parent n).toNat)
    (he : t.masks n = t.masks (t.parent n).toNat ||| 2^n) : RowOK t.masks n := by apply TundraAudit.Pastree.build_row <;> assumption

section
attribute [local aesop safe apply] parent_before earlier Plan.build from_parent

lemma positive_row (t : Plan) (n : ℕ) (hn : n < t.n) (hz : 0 < n) (ih : Rows t.masks n) :
    RowOK t.masks n := by
      (
        have ih_1 := fun i a => (ih i a).left
        have ih_4 := by unfold TundraAudit.Pastree.Rows at ih; exact ih
        have t_9 := t.build
      )
      have h_inst2 := t_9 n hz hn
      have h_inst3 := TundraAudit.Pastree.earlier t n hn hz ih
      apply TundraAudit.Pastree.from_parent
      · exact TundraAudit.Pastree.parent_before t n hn hz
      · assumption
      · exact h_inst2

@[local simp] lemma plan_root (t : Plan) : RowOK t.masks 0 := by
  have t_3 := t.root.right.right
  apply TundraAudit.Pastree.root_ok; assumption

end

attribute [local grind →] positive_row
lemma split_index (m : ℕ → ℕ) (n : ℕ) (h0 : RowOK m 0)
    (hs : 0 < n → RowOK m n) : RowOK m n := by
      (
        have h0_4 := h0.left
        have h0_5 := h0.right.right.right
        have h0_7 := h0.right.right.left
      )
      have hc0 := h0_5 0 0 h0_4 h0_4
      have hc1 := h0_7 0 h0_4
      grind

attribute [local aesop safe apply] plan_root

lemma row_cases (t : Plan) (n : ℕ) (h : 0 < n → RowOK t.masks n) : RowOK t.masks n := by
  (
    have h_1 := fun a => (h a).left
    have h_2 := fun a => (h a).right.left
    have h_3 := fun a => (h a).right.right.right
    have h_4 := fun a => (h a).right.right.left
    have t_5 := t.edge
    have t_6 := t.level
    have t_7 := t.root.right.right
    have t_8 := t.build
    have t_9 := t.size.left
    have t_10 := t.size.right
    have t_11 := t.root.left
    have t_12 := t.root.right.left
    have t_13 := fun i a a_1 => (t.edge i a a_1).left
    have t_14 := fun i a a_1 => (t.edge i a a_1).right
    have t_15 := fun i a a_1 => (t.level i a a_1).left
    have t_16 := fun i a a_1 => (t.level i a a_1).right
  )
  aesop (add safe TundraAudit.Pastree.split_index)

@[local grind →] lemma next_row (t : Plan) (n : ℕ) (hn : n < t.n) (ih : Rows t.masks n) :
    RowOK t.masks n := by
      apply TundraAudit.Pastree.row_cases
      intro h
      exact TundraAudit.Pastree.positive_row t n hn h ih

@[local grind ←] lemma rows_add (m : ℕ → ℕ) (n : ℕ) (ih : Rows m n) (hr : RowOK m n) : Rows m (n+1) := by
  have ih_7 := by unfold TundraAudit.Pastree.Rows at ih; exact ih
  grind

attribute [local aesop safe apply] rows_add next_row
attribute [local aesop safe forward] next_row

@[local grind →] lemma rows_step (t : Plan) (n : ℕ) (hn : n < t.n) (ih : Rows t.masks n) :
    Rows t.masks (n+1) := by
      have ih_1 := by unfold TundraAudit.Pastree.Rows at ih; exact ih
      have h_inst := TundraAudit.Pastree.next_row t n hn ih
      apply TundraAudit.Pastree.rows_add <;> assumption

@[local grind] def Checked (t : Plan) (n : ℕ) := n ≤ t.n → Rows t.masks n

lemma checked_zero (t : Plan) : Checked t 0 := by
  (
    have t_1 := t.build
    have t_2 := t.size.left
    have t_3 := t.size.right
    have t_4 := t.root.right.right
    have t_5 := t.edge
    have t_6 := fun i a a_1 => (t.edge i a a_1).left
    have t_7 := fun i a a_1 => (t.edge i a a_1).right
    have t_8 := t.level
    have t_9 := fun i a a_1 => (t.level i a a_1).left
    have t_10 := fun i a a_1 => (t.level i a a_1).right
    have t_11 := t.root.left
    have t_12 := t.root.right.left
  )
  cases t
  simp only [TundraAudit.Pastree.Checked, TundraAudit.Pastree.Rows] at *
  first | rfl | grind

attribute [local aesop safe apply] rows_step

lemma checked_step (t : Plan) (n : ℕ) (ih : Checked t n) : Checked t (n+1) := by
  (
    have t_4 := t.build
    have ih_5 := by unfold TundraAudit.Pastree.Checked at ih; exact ih
    have t_9 := t.edge
    have t_10 := fun i a a_1 => (t.edge i a a_1).left
    have t_11 := fun i a a_1 => (t.edge i a a_1).right
    have t_12 := t.level
    have t_13 := fun i a a_1 => (t.level i a a_1).left
  )
  have hc0 := t_4 n
  have hc1 := t_9 n
  have hc2 := t_10 n
  have hc3 := t_11 n
  have hc4 := t_12 n
  have hc5 := t_13 n
  grind

attribute [local aesop safe apply] inductive_invariant checked_zero checked_step

lemma all_checked (t : Plan) : Forever (Checked t) := by aesop (add safe TundraAudit.Pastree.inductive_invariant)

lemma rows_all (t : Plan) (n : ℕ) (hn : n ≤ t.n) : Rows t.masks n := by apply TundraAudit.Pastree.all_checked; assumption

lemma plan_rows (t : Plan) : Rows t.masks t.n := by simp [TundraAudit.Pastree.rows_all]

@[local grind →] theorem ancestry_invariants (t : Plan) (i : ℕ) (hi : i < t.n) : RowOK t.masks i := by apply TundraAudit.Pastree.plan_rows; assumption

lemma row_root (m : ℕ → ℕ) (i : ℕ) (h : RowOK m i) : Bit m i 0 := by
  have h_1 := h.left
  assumption

lemma row_self (m : ℕ → ℕ) (i : ℕ) (h : RowOK m i) : Bit m i i := by
  have h_2 := h.right.left
  assumption

lemma row_causal (m : ℕ → ℕ) (i j : ℕ) (h : RowOK m i) (hj : Bit m i j) : j ≤ i := by
  have h_3 := h.right.right.left
  exact h_3 j hj

lemma row_trans (m : ℕ → ℕ) (i j k : ℕ) (h : RowOK m i)
    (hj : Bit m i j) (hk : Bit m j k) : Bit m i k := by
      have h_4 := h.right.right.right
      exact h_4 j k hj hk

attribute [local aesop safe apply] ancestry_invariants
attribute [local aesop safe forward] ancestry_invariants

theorem ancestry_root (t : Plan) (i : ℕ) (hi : i < t.n) : Bit t.masks i 0 := by
  apply TundraAudit.Pastree.row_root
  aesop (add safe TundraAudit.Pastree.row_root)

theorem ancestry_diagonal (t : Plan) (i : ℕ) (hi : i < t.n) : Bit t.masks i i := by
  apply TundraAudit.Pastree.row_self
  aesop (add safe TundraAudit.Pastree.row_self)

theorem ancestry_causal (t : Plan) (i j : ℕ) (hi : i < t.n) (hj : Bit t.masks i j) :
    j ≤ i := by
      (
        have t_1 := t.size.left
        have t_2 := t.size.right
        have t_3 := t.root.left
        have t_4 := t.root.right.left
        have t_5 := t.root.right.right
        have t_6 := t.edge
        have t_7 := fun i a a_1 => (t.edge i a a_1).left
        have t_8 := fun i a a_1 => (t.edge i a a_1).right
        have t_9 := t.level
        have t_10 := fun i a a_1 => (t.level i a a_1).left
        have t_11 := fun i a a_1 => (t.level i a a_1).right
        have t_12 := t.build
      )
      aesop (add safe TundraAudit.Pastree.row_causal)

theorem ancestry_transitive (t : Plan) (i j k : ℕ) (hi : i < t.n)
    (hj : Bit t.masks i j) (hk : Bit t.masks j k) : Bit t.masks i k := by
      (
        have t_1 := t.root.right.right
        have t_3 := t.size.left
      )
      have h_inst7 := TundraAudit.Pastree.ancestry_invariants t i hi
      apply TundraAudit.Pastree.row_trans <;> assumption

lemma root_positive (m : ℕ → ℕ) (i : ℕ) (h : Bit m i 0) : 0 < m i := by
  have := @Nat.testBit_zero
  simp only [TundraAudit.Pastree.Bit] at *
  have hc0 := this i
  first | linarith | nlinarith | grind

attribute [local aesop safe apply] ancestry_root

theorem ancestry_positive (t : Plan) (i : ℕ) (hi : i < t.n) : 0 < t.masks i := by exact TundraAudit.Pastree.root_positive t.masks i (TundraAudit.Pastree.ancestry_root t i hi)

/-- A descending parent walk. On a malformed edge the entire accumulated
mask is discarded. One unit of fuel covers the final root check. -/
@[local grind] def ancestry (par : ℕ → ℤ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f+1, i, acc =>
    if i = 0 then (if par 0 = -1 then acc ||| 1 else 0)
    else if par i < 0 ∨ par i ≥ i then 0
    else ancestry par f (par i).toNat (acc ||| 2^i)

@[local grind] def malformed (par : ℕ → ℤ) : ℕ → ℕ → Prop
  | 0, _ => False
  | f+1, i => if i = 0 then par 0 ≠ -1
    else par i < 0 ∨ par i ≥ i ∨ malformed par f (par i).toNat

theorem bad_edge (p : ℕ → ℤ) (i f a : ℕ) (hi : 0 < i) (h : p i < 0 ∨ p i ≥ i) :
    ancestry p (f+1) i a = 0 := by fun_induction TundraAudit.Pastree.ancestry p (f + 1) i a <;> try first | grind [TundraAudit.Pastree.ancestry, pow_succ, Nat.pow_pos, Nat.cast_succ]

theorem self_loop (p : ℕ → ℤ) (h : p 1 = 1) : ancestry p 2 1 0 = 0 := by simp_all [TundraAudit.Pastree.ancestry]

@[local grind] def Rejects (p : ℕ → ℤ) (f : ℕ) :=
  ∀ i a, malformed p f i → ancestry p f i a = 0

@[local simp] lemma rejects_zero (p : ℕ → ℤ) : Rejects p 0 := by grind
@[local simp] lemma rejects_step (p : ℕ → ℤ) (f : ℕ) (ih : Rejects p f) : Rejects p (f+1) := by
  have ih_1 := by unfold TundraAudit.Pastree.Rejects at ih; exact ih
  grind [TundraAudit.Pastree.malformed, TundraAudit.Pastree.ancestry]
attribute [local aesop safe apply] rejects_zero rejects_step

lemma reject_invariant (p : ℕ → ℤ) : Forever (Rejects p) := by aesop (add safe TundraAudit.Pastree.inductive_invariant)

lemma rejects_all (p : ℕ → ℤ) (f : ℕ) : Rejects p f := by apply TundraAudit.Pastree.reject_invariant

theorem malformed_chain_rejected (p : ℕ → ℤ) (i : ℕ) (h : malformed p (i+1) i) :
    ancestry p (i+1) i 0 = 0 := by apply TundraAudit.Pastree.rejects_all; assumption

end Ancestry

section Verification

/-! Serial and tree machines both include the current anchor in history.
A microstep is a committed token. Resetting the cursor starts the next
verification round. EOS makes subsequent microsteps inert. -/
abbrev History := List ℕ
abbrev Step := History → ℕ
def isEOS (v : ℕ) := v == 200001 || v == 200008

def keyed (sample : ℕ → ℕ → History → ℕ) (seed base : ℕ) (hist : History) :=
  sample seed (base + hist.length) hist

theorem position_key (sample : ℕ → ℕ → History → ℕ) (seed base d : ℕ)
    (h path : History) (hd : path.length = d) :
    keyed sample seed base (h ++ path) = sample seed (base + (h.length + d)) (h ++ path) := by
      subst hd
      fun_induction List.length path <;> simp_all [TundraAudit.Pastree.keyed]

structure State where
  hist : History
  stopped : Bool

def advanceOne (step : Step) (s : State) : State :=
  if s.stopped then s else
  let v := step s.hist
  ⟨s.hist ++ [v], isEOS v⟩

def serial (step : Step) (s : State) (remaining : ℕ) :=
  ((advanceOne step)^[remaining] s).hist

structure Cursor where
  state : State
  node : ℕ
  used : ℕ

abbrev Child := History → ℕ → ℕ → Option ℕ

def matching (parent ids : ℕ → ℕ) (u token v : ℕ) :=
  parent v = u ∧ u < v ∧ ids v = token

def distinct (parent ids : ℕ → ℕ) :=
  ∀ i j, 0 < i → 0 < j → parent i = parent j → ids i = ids j → i = j

theorem unique_child (par ids : ℕ → ℕ) (h : distinct par ids) (u v i j : ℕ)
    (hi : matching par ids u v i) (hj : matching par ids u v j) : i = j := by
      (
        have h_1 := by unfold TundraAudit.Pastree.distinct at h; exact h
        have hi_2 := hi.left
        have hi_3 := hi.right.left
        have hi_4 := hi.right.right
        have hj_5 := hj.left
        have hj_6 := hj.right.left
        have hj_7 := hj.right.right
      )
      have hc0 := h_1 i j
      have hc1 := h_1 j i
      grind

def navigate (next : Child) (s : Cursor) (v : ℕ) : ℕ × ℕ :=
  if s.used + 1 ≥ 16 || isEOS v then (0,0) else
  match next s.state.hist s.node v with
  | none => (0,0)
  | some i => (i, s.used+1)

def commit (step : Step) (next : Child) (s : Cursor) : Cursor :=
  if s.state.stopped then s else
  let v := step s.state.hist
  let nav := navigate next s v
  ⟨⟨s.state.hist ++ [v], isEOS v⟩, nav.1, nav.2⟩

lemma commit_project (step : Step) (next : Child) (s : Cursor) :
    (commit step next s).state = advanceOne step s.state := by
      cases s
      simp only [TundraAudit.Pastree.commit, TundraAudit.Pastree.advanceOne, TundraAudit.Pastree.isEOS] at *
      grind

lemma simulation (step : Step) (next : Child) :
    Function.Semiconj Cursor.state (commit step next) (advanceOne step) := by apply TundraAudit.Pastree.commit_project

lemma simulation_iter (step : Step) (next : Child) (n : ℕ) :
    Function.Semiconj Cursor.state ((commit step next)^[n]) ((advanceOne step)^[n]) := by simp only [Function.Semiconj.iterate_right, TundraAudit.Pastree.simulation]

@[local simp] lemma project_iter (step : Step) (next : Child) (s : Cursor) (n : ℕ) :
    ((commit step next)^[n] s).state = (advanceOne step)^[n] s.state := by apply TundraAudit.Pastree.simulation_iter

def runTree (step : Step) (next : Child) (s : Cursor) (remaining : ℕ) :=
  ((commit step next)^[remaining] s).state.hist

@[local simp] theorem tree_matches_serial_trajectory (step : Step) (next : Child) (s : Cursor) (remaining : ℕ) :
    runTree step next s remaining = serial step s.state remaining := by
      cases s
      simp only [TundraAudit.Pastree.runTree, TundraAudit.Pastree.serial] at *
      simp_all

/-- Count further matches, with at most fifteen further iterations. -/
def more (step : Step) (next : Child) : ℕ → Cursor → ℕ
  | 0, _ => 0
  | n+1, s =>
    let t := commit step next s
    if t.used = 0 then 0 else 1 + more step next n t

def roundCount (step : Step) (next : Child) (s : Cursor) (remaining : ℕ) :=
  min remaining (1 + min 15 (more step next 15 s))

def accept_tree (step : Step) (next : Child) (s : Cursor) (remaining : ℕ) :=
  runTree step next s (roundCount step next s remaining)

@[local grind .] theorem round_progress (step : Step) (next : Child) (s : Cursor) (n : ℕ) (hn : 0 < n) :
    1 ≤ roundCount step next s n ∧ roundCount step next s n ≤ 16 ∧ roundCount step next s n ≤ n := by
      refine ⟨?_, ?_⟩
      · (cases s; simp only [TundraAudit.Pastree.roundCount] at *; grind)
      · refine ⟨?_, ?_⟩
        · (cases s; simp only [TundraAudit.Pastree.roundCount] at *; grind)
        · (cases s; simp only [TundraAudit.Pastree.roundCount] at *; grind)

theorem accept_tree_sound_prefix (step : Step) (next : Child) (s : Cursor) (n : ℕ) (hn : 0 < n)
    (_live : s.state.stopped = false) :
    1 ≤ roundCount step next s n ∧ roundCount step next s n ≤ 16 ∧
    accept_tree step next s n = serial step s.state (roundCount step next s n) := by
      refine ⟨?_, ?_⟩
      · have := @TundraAudit.Pastree.round_progress
        aesop (add safe TundraAudit.Pastree.round_progress)
      · refine ⟨?_, ?_⟩
        · have := @TundraAudit.Pastree.tree_matches_serial_trajectory
          (cases s; simp only [TundraAudit.Pastree.roundCount] at *; grind)
        · apply TundraAudit.Pastree.tree_matches_serial_trajectory

/-- A scan either exhausts all candidates or returns a matching index.
The contract permits any enumeration order. -/
def Scan (par ids : ℕ → ℕ) (u v : ℕ) (answer : Option ℕ) :=
  (answer = none ∧ ∀ i, ¬ matching par ids u v i) ∨
  ∃ i, answer = some i ∧ matching par ids u v i

attribute [local grind →] unique_child

theorem scan_deterministic (par ids : ℕ → ℕ) (h : distinct par ids) (u v : ℕ)
    (a b : Option ℕ) (ha : Scan par ids u v a) (hb : Scan par ids u v b) : a = b := by
      have h_1 := by unfold TundraAudit.Pastree.distinct at h; exact h
      have := @TundraAudit.Pastree.unique_child
      simp only [TundraAudit.Pastree.distinct, TundraAudit.Pastree.Scan, TundraAudit.Pastree.matching] at *
      have hc0 := h u u
      have hc1 := h u v
      have hc2 := h v u
      have hc3 := h v v
      have hc4 := h_1 u u
      have hc5 := h_1 u v
      have hc6 := h_1 v u
      have hc7 := h_1 v v
      have hc8 := this par par
      have hc9 := this par ids h u u
      have hc10 := this par ids h u v
      have hc11 := this par ids h v u
      have hc12 := this par ids h v v
      have hc13 := this ids par
      have hc14 := this ids ids
      first | linarith | grind

def Scans (par ids : History → ℕ → ℕ) (find : Child) :=
  ∀ hist u v, Scan (par hist) (ids hist) u v (find hist u v)

attribute [local grind →] scan_deterministic

lemma lookup_at (par ids : History → ℕ → ℕ) (h : ∀ hist, distinct (par hist) (ids hist))
    (a b : Child) (ha : Scans par ids a) (hb : Scans par ids b)
    (hist : History) (u v : ℕ) : a hist u v = b hist u v := by
      unfold TundraAudit.Pastree.Child at a
      unfold TundraAudit.Pastree.Child at b
      (
        have ha_1 := by unfold TundraAudit.Pastree.Scans at ha; exact ha
        have hb_2 := by unfold TundraAudit.Pastree.Scans at hb; exact hb
      )
      aesop (add safe TundraAudit.Pastree.scan_deterministic)

lemma child_ext (a b : Child) (h : ∀ hist u v, a hist u v = b hist u v) : a = b := by aesop (add safe _root_.funext)

attribute [local aesop safe apply] child_ext

lemma lookup_unique (par ids : History → ℕ → ℕ) (h : ∀ hist, distinct (par hist) (ids hist))
    (a b : Child) (ha : Scans par ids a) (hb : Scans par ids b) : a = b := by
      unfold TundraAudit.Pastree.Child at a
      unfold TundraAudit.Pastree.Child at b
      have hb_2 := by unfold TundraAudit.Pastree.Scans at hb; exact hb
      aesop (add safe TundraAudit.Pastree.lookup_at)

attribute [local grind →] lookup_unique
attribute [local aesop safe forward] lookup_unique

theorem sibling_order_independent (par ids : History → ℕ → ℕ) (h : ∀ hist, distinct (par hist) (ids hist))
    (a b : Child) (ha : Scans par ids a) (hb : Scans par ids b) (step : Step) (n : ℕ) (s : Cursor) :
    (commit step a)^[n] s = (commit step b)^[n] s := by
      unfold TundraAudit.Pastree.Child at a
      unfold TundraAudit.Pastree.Child at b
      have ha_1 := by unfold TundraAudit.Pastree.Scans at ha; exact ha
      aesop (add safe TundraAudit.Pastree.lookup_unique)

theorem live_emission (step : Step) (next : Child) (s : Cursor) (h : s.state.stopped = false) :
    (commit step next s).state.hist = s.state.hist ++ [step s.state.hist] := by
      cases s
      simp only [TundraAudit.Pastree.commit] at *
      grind

theorem stop_on_eos (step : Step) (s : State)
    (he : step s.hist = 200001 ∨ step s.hist = 200008) : (advanceOne step s).stopped = true := by
      cases s
      simp only [TundraAudit.Pastree.advanceOne, TundraAudit.Pastree.isEOS] at *
      first | rfl | grind

lemma stopped_fixed (step : Step) (s : State) (hs : s.stopped = true) : advanceOne step s = s := by
  cases s
  simp only [TundraAudit.Pastree.advanceOne] at *
  grind

@[local simp] lemma stopped_iter (step : Step) (s : State) (hs : s.stopped = true) (n : ℕ) :
    (advanceOne step)^[n] s = s := by exact Function.iterate_fixed (TundraAudit.Pastree.stopped_fixed step s hs) n

attribute [local simp] serial

theorem stopped_serial (step : Step) (s : State) (hs : s.stopped = true) (n : ℕ) :
    serial step s n = s.hist := by aesop (add safe TundraAudit.Pastree.stopped_iter)

/-- The soft-capped logits and Philox-to-Gumbel transform are opaque.
Only the history and the three counter inputs can affect the scores.
The same deterministic max reducer (smaller ID wins ties) is used twice. -/
def gumbelSample (logit : History → ℕ → ℚ) (noise : ℕ → ℕ → ℕ → ℚ)
    (argmax : (ℕ → ℚ) → ℕ) (temp : ℚ) (seed pos : ℕ) (hist : History) :=
  argmax (fun id => logit hist id + temp * noise seed pos id)

theorem gumbel_at_depth (logit : History → ℕ → ℚ) (noise : ℕ → ℕ → ℕ → ℚ)
    (argmax : (ℕ → ℚ) → ℕ) (temp : ℚ) (seed base d : ℕ)
    (h path : History) (hd : path.length = d) :
    keyed (gumbelSample logit noise argmax temp) seed base (h ++ path) =
    gumbelSample logit noise argmax temp seed (base + (h.length + d)) (h ++ path) := by apply TundraAudit.Pastree.position_key; assumption

theorem gumbel_trajectory (logit : History → ℕ → ℚ) (noise : ℕ → ℕ → ℕ → ℚ)
    (argmax : (ℕ → ℚ) → ℕ) (temp : ℚ) (seed base : ℕ) (next : Child) (s : Cursor) (n : ℕ) :
    runTree (keyed (gumbelSample logit noise argmax temp) seed base) next s n =
    serial (keyed (gumbelSample logit noise argmax temp) seed base) s.state n := by apply TundraAudit.Pastree.tree_matches_serial_trajectory

end Verification

section Nucleus

/-! Bit patterns for nonnegative binary32 weights. Within the top binade
below one, a significand unit is 2⁻²⁴. Lower binades are below 1/2. -/
@[local grind] def word (e m : ℕ) := e * 8388608 + m
@[local grind] def unitFields (e m : ℕ) := m < 8388608 ∧ (e < 127 ∨ e = 127 ∧ m = 0)

theorem word_order (e m f n : ℕ) (hm : m < 8388608) (hn : n < 8388608) :
    word e m < word f n ↔ e < f ∨ e = f ∧ m < n := by
      constructor
      · intro h
        grind
      · intro h
        refine not_le.mp (LT.lt.not_ge (lt_iff_le_and_ne.mpr (lt_iff_le_and_ne.mp ((lt_iff_lt_of_le_iff_le ?_).mp hm))))
        constructor
        · intro h1
          omega
        · intro h1
          (have h_inst := LT.lt.not_ge hm; simp only [h_inst])
          grind

@[local grind .] theorem word_bound (e m : ℕ) (h : unitFields e m) :
    e ≤ 127 ∧ word e m ≤ 0x3F800000 ∧ word e m < 2^30 := by
      refine ⟨?_, ?_⟩
      · grind
      · refine ⟨?_, ?_⟩
        · grind (splits := 4) (ematch := 3)
        · (simp only [pow_succ] at *; grind)

theorem radix_high_bits (e m : ℕ) (h : unitFields e m) :
    (word e m).testBit 31 = false ∧ (word e m).testBit 30 = false := by
      refine ⟨?_, ?_⟩
      · apply Nat.testBit_lt_two_pow
        have h_inst := TundraAudit.Pastree.word_bound e m h
        obtain ⟨h_insta, h_instb⟩ := h_inst
        obtain ⟨h_instba, h_instbb⟩ := h_instb
        linarith [Nat.testBit_lt_two_pow h_instbb]
      · apply Nat.testBit_lt_two_pow
        (have h_inst := TundraAudit.Pastree.word_bound e m h; simp only [h_inst])

@[local grind] def radixStep (pref bit : ℕ) (need above : ℚ) :=
  (if above ≥ need then pref ||| bit else pref, if above ≥ need then need else need - above)

theorem radix_need_positive (a b : ℕ) (r w : ℚ) (hr : 0 < r) :
    0 < (radixStep a b r w).2 := by
  unfold radixStep
  split_ifs with h
  · exact hr
  · exact sub_pos.mpr (lt_of_not_ge h)

/-- Exact units of 2⁻²⁴ in the last binade. Values lower than that
binade are included without imposing a coarser quantization on them. -/
@[local grind] def F32BelowOne (p : ℚ) :=
  (0 ≤ p ∧ p < 1/2) ∨ ∃ m : ℕ, (m : ℚ) ≤ 8388607 ∧ 16777216 * p = 8388608 + (m : ℚ)

@[local grind .] lemma f32_spacing (p : ℚ) (hp : F32BelowOne p) : 1 - p ≥ 1/16777216 := by grind

theorem top_p_f32_gap_dominates_f64_drift (p : ℚ) (hp : F32BelowOne p)
    (v : ℕ) (hv : (v : ℚ) ≤ 67108864) :
    (v : ℚ) / 9007199254740992 ≤ 1/134217728 ∧
    8 * (1/134217728 : ℚ) ≤ 1-p ∧ (v : ℚ) / 9007199254740992 < 1-p := by
      refine ⟨?_, ?_⟩
      · (rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
      · refine ⟨?_, ?_⟩
        · grind
        · grind

/-- Count by prefix differences. lo and hi are inclusive. -/
@[local grind] def tieSearch (pref : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, lo, _, _ => lo
  | fuel+1, lo, hi, count =>
    let mid := (lo+hi)/2
    let k := pref (mid+1) - pref lo
    if lo ≥ hi then lo else if k ≥ count then tieSearch pref fuel lo mid count
    else tieSearch pref fuel (mid+1) hi (count-k)

@[local grind] def tieBound (p : ℕ → ℕ) (f : ℕ) :=
  ∀ lo hi c, lo ≤ hi → hi-lo ≤ f → lo ≤ tieSearch p f lo hi c ∧ tieSearch p f lo hi c ≤ hi

@[local simp] lemma tieBound_zero (p : ℕ → ℕ) : tieBound p 0 := by grind [TundraAudit.Pastree.tieBound]
@[local simp] lemma tieBound_step (p : ℕ → ℕ) (f : ℕ) (ih : tieBound p f) : tieBound p (f+1) := by
  (
    have ih_1 := by unfold TundraAudit.Pastree.tieBound at ih; exact ih
    have ih_2 := fun lo hi c a a_1 => (ih lo hi c a a_1).left
    have ih_3 := fun lo hi c a a_1 => (ih lo hi c a a_1).right
  )
  grind

attribute [local aesop safe apply] tieBound_zero tieBound_step inductive_invariant

lemma tieBounds (p : ℕ → ℕ) : Forever (tieBound p) := by aesop (add safe TundraAudit.Pastree.inductive_invariant)

lemma tieBound_all (p : ℕ → ℕ) (f : ℕ) : tieBound p f := by apply TundraAudit.Pastree.tieBounds

@[local grind] def tieClamp (p : ℕ → ℕ) (f : ℕ) :=
  ∀ lo hi c, lo ≤ hi → hi-lo ≤ f → p (hi+1) < p lo + c → tieSearch p f lo hi c = hi

@[local simp] lemma tieClamp_zero (p : ℕ → ℕ) : tieClamp p 0 := by grind
lemma clamp_arith (x y z c : ℕ) (h : x ≤ y) (hy : y ≤ z) (hc : z < x + c) :
    y-x < c ∧ z < y + (c-(y-x)) := by
      refine ⟨?_, ?_⟩
      · omega
      · omega

lemma mid_low (p : ℕ → ℕ) (mono : ∀ i j, i ≤ j → p i ≤ p j)
    (lo hi : ℕ) (hl : lo < hi) : p lo ≤ p ((lo+hi)/2+1) := by
      have h_fc1 : p lo ≤ p ((lo + hi) / 2 + 1) := mono lo ((lo + hi) / 2 + 1) (by omega)
      exact h_fc1

lemma mid_high (p : ℕ → ℕ) (mono : ∀ i j, i ≤ j → p i ≤ p j)
    (lo hi : ℕ) (hl : lo < hi) : p ((lo+hi)/2+1) ≤ p (hi+1) := by
      have h_fc1 : p ((lo + hi) / 2 + 1) ≤ p (hi + 1) := mono ((lo + hi) / 2 + 1) (hi + 1) (by omega)
      exact h_fc1

attribute [local aesop safe apply] mid_low mid_high clamp_arith

/-- A cumulative tie count is nondecreasing. -/
def Cum (p : ℕ → ℕ) := ∀ i j, i ≤ j → p i ≤ p j

@[local grind →] lemma cum_left (p : ℕ → ℕ) (hm : Cum p) (lo hi : ℕ) (hl : lo < hi) :
    p lo ≤ p ((lo+hi)/2+1) := by
      have hm_1 := by unfold TundraAudit.Pastree.Cum at hm; exact hm
      apply TundraAudit.Pastree.mid_low <;> assumption

@[local grind →] lemma cum_right (p : ℕ → ℕ) (hm : Cum p) (lo hi : ℕ) (hl : lo < hi) :
    p ((lo+hi)/2+1) ≤ p (hi+1) := by
      have hm_1 := by unfold TundraAudit.Pastree.Cum at hm; exact hm
      apply TundraAudit.Pastree.mid_high <;> assumption

attribute [local aesop safe forward] cum_left cum_right
attribute [local aesop safe apply] cum_left cum_right
def Overshoot (x y z c : ℕ) := y-x < c ∧ z < y + (c-(y-x))

lemma skip_valid (x y z c : ℕ) (h : x ≤ y) (hy : y ≤ z) (hc : z < x + c) :
    Overshoot x y z c := by apply TundraAudit.Pastree.clamp_arith <;> assumption

attribute [local aesop safe apply] skip_valid

lemma clamp_right (p : ℕ → ℕ) (mono : Cum p)
    (lo hi c : ℕ) (hl : lo < hi) (hc : p (hi+1) < p lo + c) :
    Overshoot (p lo) (p ((lo+hi)/2+1)) (p (hi+1)) c := by
      have mono_1 := by unfold TundraAudit.Pastree.Cum at mono; exact mono
      aesop (add safe TundraAudit.Pastree.skip_valid)

def RightBranch (p : ℕ → ℕ) := ∀ lo hi c, lo < hi → p (hi+1) < p lo + c →
    p ((lo+hi)/2+1) - p lo < c ∧
    p (hi+1) < p ((lo+hi)/2+1) + (c - (p ((lo+hi)/2+1) - p lo))

lemma moves_right (p : ℕ → ℕ) (mono : Cum p) : RightBranch p := by
  have mono_1 := by unfold TundraAudit.Pastree.Cum at mono; exact mono
  exact TundraAudit.Pastree.clamp_right ‹_› ‹_›

lemma clamp_induction (p : ℕ → ℕ) (h : RightBranch p) (f : ℕ) (ih : tieClamp p f) :
    tieClamp p (f+1) := by
      (
        have ih_1 := by unfold TundraAudit.Pastree.tieClamp at ih; exact ih
        have h_2 := by unfold TundraAudit.Pastree.RightBranch at h; exact h
      )
      grind

attribute [local aesop safe apply] moves_right

@[local simp] lemma tieClamp_step (p : ℕ → ℕ) (mono : Cum p) (f : ℕ) (ih : tieClamp p f) :
    tieClamp p (f+1) := by
      (
        have ih_1 := by unfold TundraAudit.Pastree.tieClamp at ih; exact ih
        have mono_2 := by unfold TundraAudit.Pastree.Cum at mono; exact mono
      )
      aesop (add safe TundraAudit.Pastree.clamp_induction)
attribute [local aesop safe apply] tieClamp_zero tieClamp_step

lemma tieClamps (p : ℕ → ℕ) (mono : Cum p) : Forever (tieClamp p) := by aesop (add safe TundraAudit.Pastree.inductive_invariant)

lemma tieClamp_all (p : ℕ → ℕ) (mono : Cum p) (f : ℕ) : tieClamp p f := by
  have mono_1 := by unfold TundraAudit.Pastree.Cum at mono; exact mono
  apply TundraAudit.Pastree.tieClamps; assumption

lemma bounds_of (p : ℕ → ℕ) (f lo hi c : ℕ) (h : tieBound p f) (hl : lo ≤ hi) (hf : hi-lo ≤ f) :
    lo ≤ tieSearch p f lo hi c ∧ tieSearch p f lo hi c ≤ hi := by
      refine ⟨?_, ?_⟩
      · induction f generalizing lo hi c <;> simp_all [TundraAudit.Pastree.tieSearch, TundraAudit.Pastree.tieBound]
      · induction f generalizing lo hi c <;> simp_all [TundraAudit.Pastree.tieSearch, TundraAudit.Pastree.tieBound]

attribute [local grind .] bounds_of
attribute [local aesop safe apply] bounds_of

lemma limits_at (p : ℕ → ℕ) (n c : ℕ) (h : tieBound p n) :
    tieSearch p n 0 (n-1) c ≤ n-1 := by
      (
        have h_1 := by unfold TundraAudit.Pastree.tieBound at h; exact h
        have h_2 := fun lo hi c a a_1 => (h lo hi c a a_1).left
        have h_3 := fun lo hi c a a_1 => (h lo hi c a a_1).right
      )
      aesop (add safe TundraAudit.Pastree.bounds_of)

lemma tie_limits (p : ℕ → ℕ) (n c : ℕ) :
    tieSearch p n 0 (n-1) c ≤ n-1 := by simp only [TundraAudit.Pastree.limits_at, TundraAudit.Pastree.tieBound_all]

lemma clamp_of (p : ℕ → ℕ) (f lo hi c : ℕ) (h : tieClamp p f) (hl : lo ≤ hi) (hf : hi-lo ≤ f)
    (hc : p (hi+1) < p lo + c) : tieSearch p f lo hi c = hi := by
      have h_1 := by unfold TundraAudit.Pastree.tieClamp at h; exact h
      exact h_1 lo hi c hl hf hc

lemma prefix_end (p : ℕ → ℕ) (n c : ℕ) (hn : 0 < n) (h : p n < c) : p (n-1+1) < p 0 + c := by grind (splits := 4) (ematch := 3)

attribute [local grind =] clamp_of
attribute [local aesop safe apply] clamp_of prefix_end

lemma overflow_at (p : ℕ → ℕ) (n c : ℕ) (hn : 0 < n) (h : p n < c) (ih : tieClamp p n) :
    tieSearch p n 0 (n-1) c = n-1 := by aesop (add safe TundraAudit.Pastree.clamp_of)

attribute [local aesop safe apply] tieClamp_all

lemma tie_overflow (p : ℕ → ℕ) (mono : Cum p) (n c : ℕ) (hn : 0 < n)
    (h : p n < c) : tieSearch p n 0 (n-1) c = n-1 := by
      have mono_1 := by unfold TundraAudit.Pastree.Cum at mono; exact mono
      aesop (add safe TundraAudit.Pastree.overflow_at)

theorem tie_search_safe (p : ℕ → ℕ) (mono : Cum p) (n c : ℕ) (hn : 0 < n) :
    tieSearch p n 0 (n-1) c ≤ n-1 ∧ (p n < c → tieSearch p n 0 (n-1) c = n-1) := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.Pastree.tie_limits
      · intro h
        apply TundraAudit.Pastree.tie_overflow <;> assumption

end Nucleus

section Distribution

section SpecInfer
variable {V : ℕ}
abbrev Dist (V : ℕ) := Fin V → ℚ
@[local grind] def PMF (p : Dist V) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
@[local grind] def res_num (p q : Dist V) (y : Fin V) := max 0 (p y - q y)
@[local simp] def res_mass (p q : Dist V) := ∑ y, res_num p q y
@[local grind] def updated (p q : Dist V) (y : Fin V) := res_num p q y / res_mass p q

lemma scalar_split (a b : ℚ) : min a b + max 0 (a-b) = a := by grind

@[local simp] theorem specinfer_one (p q : Dist V) (y : Fin V) :
    min (p y) (q y) + res_num p q y = p y := by apply TundraAudit.Pastree.scalar_split

@[local simp] lemma num_nonneg (p q : Dist V) (i : Fin V) : 0 ≤ res_num p q i := by apply _root_.le_max_left

@[local simp] lemma total_nonneg (f : Dist V) (h : ∀ i ∈ Finset.univ, 0 ≤ f i) : 0 ≤ ∑ i, f i := by exact Finset.sum_nonneg fun i hi => by exact h i hi

@[local simp] lemma total_bound (f : Dist V) (h : ∀ i ∈ Finset.univ, 0 ≤ f i) (j : Fin V) :
    f j ≤ ∑ i, f i := by aesop (add safe Finset.single_le_sum)

@[local simp] lemma univ_nonneg (p q : Dist V) : ∀ i ∈ Finset.univ, 0 ≤ res_num p q i := by simp

attribute [local aesop safe apply] total_bound total_nonneg num_nonneg

theorem res_mass_nonneg (p q : Dist V) : 0 ≤ res_mass p q := by simp

@[local grind .] lemma num_le_mass (p q : Dist V) (y : Fin V) : res_num p q y ≤ res_mass p q := by simp

lemma collect (f g : Dist V) : (∑ i, f i) + (∑ i, g i) = ∑ i, (f i + g i) := by rw [show ∑ i : Fin V, (f i + g i) = ∑ i : Fin V, f i + ∑ i : Fin V, g i from (Finset.sum_congr rfl fun i _ => show f i + g i = f i + g i from by rfl).trans (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) rfl rfl))]

@[local grind =] theorem specinfer_mass (p q : Dist V) :
    (∑ y, min (p y) (q y)) + res_mass p q = ∑ y, p y := by simp [TundraAudit.Pastree.collect]

attribute [-simp] res_mass
attribute [local simp] specinfer_mass

theorem pmf_split (p q : Dist V) (hp : PMF p) :
    (∑ y, min (p y) (q y)) + res_mass p q = 1 := by grind

lemma diff_le (p q : Dist V) (y : Fin V) : p y - q y ≤ res_num p q y := by apply _root_.le_max_right

lemma num_zero_upper (p q : Dist V) (h : res_mass p q = 0) (y : Fin V) :
    res_num p q y ≤ 0 := by
      have := @TundraAudit.Pastree.num_le_mass
      exact Rat.le_trans (this _ _ _) (by linarith)

lemma diff_nonpos (p q : Dist V) (y : Fin V) (h : res_num p q y ≤ 0) :
    p y ≤ q y := by simp_all [TundraAudit.Pastree.res_num]

attribute [local aesop safe apply] num_zero_upper diff_nonpos

lemma zero_implies_le (p q : Dist V) (h : res_mass p q = 0) (y : Fin V) :
    p y ≤ q y := by exact TundraAudit.Pastree.diff_nonpos p q y (TundraAudit.Pastree.num_zero_upper p q h y)

lemma equal_totals (p q : Dist V) (h : ∀ i ∈ Finset.univ, p i ≤ q i) :
    (∑ i, p i) = ∑ i, q i ↔ ∀ i ∈ Finset.univ, p i = q i := by exact Finset.sum_eq_sum_iff_of_le ‹_›

lemma dominated_iff (p q : Dist V) (h : ∀ i, p i ≤ q i) :
    (∑ i, p i) = ∑ i, q i ↔ ∀ i, p i = q i := by
  simpa only [Finset.mem_univ, forall_true_left] using equal_totals p q (fun i _ => h i)

lemma equal_pointwise (p q : Dist V) (h : ∀ i, p i ≤ q i) (hs : (∑ i, p i) = ∑ i, q i) :
    ∀ i, p i = q i := by
  exact (dominated_iff p q h).mp hs

lemma equal_distributions (p q : Dist V) (h : ∀ i, p i ≤ q i) (hs : (∑ i, p i) = ∑ i, q i) :
    p = q := by aesop (add safe TundraAudit.Pastree.equal_pointwise)

lemma equal_of_dominated (p q : Dist V) (hp : PMF p) (hq : PMF q)
    (h : ∀ i, p i ≤ q i) : p = q := by
      unfold TundraAudit.Pastree.Dist at p
      unfold TundraAudit.Pastree.Dist at q
      (
        have hp_1 := hp.left
        have hp_2 := hp.right
        have hq_3 := hq.left
        have hq_4 := hq.right
      )
      aesop (add safe TundraAudit.Pastree.equal_distributions)

@[local simp] lemma self_mass (p : Dist V) : res_mass p p = 0 := by grind [TundraAudit.Pastree.res_mass, Finset.sum_const_zero]

attribute [local aesop safe apply] equal_of_dominated zero_implies_le

lemma zero_equal (p q : Dist V) (hp : PMF p) (hq : PMF q) (h : res_mass p q = 0) : p = q := by
  unfold TundraAudit.Pastree.Dist at p
  unfold TundraAudit.Pastree.Dist at q
  apply TundraAudit.Pastree.equal_of_dominated
  · exact of_eq_true (eq_true hp)
  · exact of_eq_true (eq_true hq)
  · intro i
    apply TundraAudit.Pastree.zero_implies_le; assumption

theorem res_mass_zero_iff (p q : Dist V) (hp : PMF p) (hq : PMF q) :
    res_mass p q = 0 ↔ p = q := by
      constructor
      · intro h
        unfold TundraAudit.Pastree.Dist at p
        unfold TundraAudit.Pastree.Dist at q
        apply TundraAudit.Pastree.zero_equal <;> assumption
      · intro h
        subst h
        unfold TundraAudit.Pastree.Dist at p
        apply TundraAudit.Pastree.self_mass

@[local grind =] lemma reweight (a b : ℚ) (ha : 0 ≤ a) (hb : a ≤ b) : b * (a / b) = a := by grind (splits := 4) (ematch := 3)

attribute [local aesop safe apply] reweight num_le_mass

@[local simp] theorem sibling_step (p q : Dist V) (y : Fin V) :
    min (p y) (q y) + res_mass p q * updated p q y = p y := by grind

/-- Acceptance contributes min(p,q). The continuation is conditional on
rejection and receives the normalized residual. The empty list draws the bonus. -/
@[local simp] def marginal : List (Dist V) → Dist V → Dist V
  | [], p => p
  | q :: qs, p => fun y => min (p y) (q y) + res_mass p q * marginal qs (updated p q) y

lemma sibling_point (q : Dist V) (qs : List (Dist V)) (ih : marginal qs = id)
    (p : Dist V) (y : Fin V) : marginal (q :: qs) p y = p y := by aesop (add safe TundraAudit.Pastree.sibling_step)

@[local simp] lemma sibling_cons (q : Dist V) (qs : List (Dist V)) (ih : marginal qs = id) :
    marginal (q :: qs) = id := by
      funext x x1
      simp [ih]

@[local simp] lemma sibling_nil : @marginal V [] = id := by
  funext x x1
  rfl

lemma list_propagate (P : List (Dist V) → Prop) (hz : P [])
    (hs : ∀ q qs, P qs → P (q :: qs)) (qs : List (Dist V)) : P qs := by apply List.rec <;> assumption

def ExactLaw (qs : List (Dist V)) := marginal qs = id
def AllLists (P : List (Dist V) → Prop) := ∀ qs, P qs

lemma list_invariant (P : List (Dist V) → Prop) (hz : P [])
    (hs : ∀ q qs, P qs → P (q :: qs)) : AllLists P := by apply TundraAudit.Pastree.list_propagate <;> assumption

lemma exact_nil : @ExactLaw V [] := by exact TundraAudit.Pastree.sibling_nil

lemma exact_cons (q : Dist V) (qs : List (Dist V)) (ih : ExactLaw qs) : ExactLaw (q :: qs) := by apply TundraAudit.Pastree.sibling_cons; assumption

attribute [local aesop safe apply] exact_nil exact_cons list_invariant

lemma all_exact : AllLists (@ExactLaw V) := by aesop (add safe TundraAudit.Pastree.list_invariant)

@[local simp] lemma marginal_id (qs : List (Dist V)) : marginal qs = id := by apply TundraAudit.Pastree.all_exact

theorem specinfer_list_telescopes (qs : List (Dist V)) (p : Dist V) (y : Fin V) :
    marginal qs p y = p y := by simp
end SpecInfer

/-! Finding 2. Sorted token orders are [0,1,2] and [1,0,2].
At the target tie the smaller ID 0 precedes 2. -/
def triple (a b c : ℚ) (i : Fin 3) := if i.val = 0 then a else if i.val = 1 then b else c
def proposal := triple (3/4) (1/4) 0
def target := triple (1/4) (1/2) (1/4)

/-- Nucleus in descending weight order, with the permutation supplied explicitly. -/
def nucleus3 (p : Dist 3) (a b c : Fin 3) (cut : ℚ) (i : Fin 3) :=
  if cut ≤ p a then (if i = a then 1 else 0)
  else if cut ≤ p a + p b then (if i = c then 0 else p i / (p a + p b))
  else p i

def prepare (fixed draft : Bool) : Dist 3 :=
  if draft then (if fixed then proposal else nucleus3 proposal 0 1 2 (7/10))
  else nucleus3 target 1 0 2 (7/10)

@[local grind] def decision (p q u : ℚ) : ℤ :=
  if 0 < q ∧ 0 ≤ u ∧ u < 1 then (if u*q < p then 1 else 0) else -1

theorem proposal_truncation :
    prepare false true 0 = 1 ∧ prepare false true 1 = 0 ∧ prepare false true 2 = 0 := by
      refine ⟨?_, ?_⟩
      · decide +kernel
      · refine ⟨?_, ?_⟩
        · decide +kernel
        · decide +kernel

@[local grind .] theorem target_truncation :
    prepare false false 0 = 1/3 ∧ prepare false false 1 = 2/3 ∧ prepare false false 2 = 0 := by
      refine ⟨?_, ?_⟩
      · decide +kernel
      · refine ⟨?_, ?_⟩
        · decide +kernel
        · decide +kernel

theorem raw_support : prepare true true 0 = 3/4 ∧ prepare true true 1 = 1/4 := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

theorem rejection_lengths : (1 - 1/3 : ℚ) = 2/3 ∧ (1 - 1/4 : ℚ) = 3/4 := by
  refine ⟨?_, ?_⟩
  · norm_num
  · norm_num

@[local grind] def firstRejected (u : ℚ) :=
  decision (prepare false false 0) (prepare false true 0) u = 0

lemma unit_rejection (p u : ℚ) (hu : 0 ≤ u) (hv : u < 1) :
    decision p 1 u = 0 ↔ p ≤ u := by
      constructor
      · intro h
        simp_all [TundraAudit.Pastree.decision]
      · intro h
        simp_all [TundraAudit.Pastree.decision]

attribute [local simp] target_truncation proposal_truncation raw_support firstRejected unit_rejection

@[local grind =] theorem rejection_interval (u : ℚ) (hu : 0 ≤ u) (hv : u < 1) :
    firstRejected u ↔ 1/3 ≤ u := by
  aesop

@[local grind =] theorem second_invalid (r u : ℚ) : decision r (prepare false true 1) u = -1 := by
  simp only [TundraAudit.Pastree.proposal_truncation]
  aesop (add safe TundraAudit.Pastree.proposal_truncation)

lemma valid_decision (p q u : ℚ) (hq : 0 < q) (hu : 0 ≤ u) (hu' : u < 1) :
    decision p q u ≠ -1 := by
      intro h
      grind

theorem proposal_positive : 0 < prepare true true 0 ∧ 0 < prepare true true 1 := by
  refine ⟨?_, ?_⟩
  · norm_num
  · norm_num

lemma valid_second (s v : ℚ) (hv : 0 ≤ v) (hv' : v < 1) :
    decision s (prepare true true 1) v ≠ -1 := by
      intro h
      have := @TundraAudit.Pastree.proposal_positive
      obtain ⟨thisa, thisb⟩ := this
      apply TundraAudit.Pastree.valid_decision <;> assumption

lemma valid_first (r u : ℚ) (hu : 0 ≤ u) (hu' : u < 1) :
    decision r (prepare true true 0) u ≠ -1 := by
      intro h
      have := @TundraAudit.Pastree.proposal_positive
      obtain ⟨thisa, thisb⟩ := this
      grind

attribute [local aesop safe apply] valid_first valid_second

theorem fixed_valid (r s u v : ℚ) (hu : 0 ≤ u) (hu' : u < 1) (hv : 0 ≤ v) (hv' : v < 1) :
    decision r (prepare true true 0) u ≠ -1 ∧ decision s (prepare true true 1) v ≠ -1 := by
      refine ⟨?_, ?_⟩
      · intro h
        have := @TundraAudit.Pastree.valid_first
        aesop (add safe TundraAudit.Pastree.valid_first)
      · intro h
        apply TundraAudit.Pastree.valid_second <;> assumption

@[local simp] lemma unfiltered_zero : target 0 = 1/4 := by rfl

/-- Uniform interval lengths are conditional on the supplied first proposal.
Truncating only q while retaining the original target changes the threshold. -/

theorem unfiltered_target_interval (u : ℚ) (hu : 0 ≤ u) (hv : u < 1) :
    decision (target 0) (prepare false true 0) u = 0 ↔ 1/4 ≤ u := by
  aesop

def remainingMass (fixed : Bool) := res_mass (prepare fixed false) (prepare fixed true)
def secondTarget (fixed : Bool) := updated (prepare fixed false) (prepare fixed true) 1

theorem rejected_mass : remainingMass false = 2/3 ∧ remainingMass true = 5/12 := by
  refine ⟨?_, ?_⟩
  · · decide +kernel
  · · decide +kernel
theorem second_target : secondTarget false = 1 ∧ secondTarget true = 1 := by
  refine ⟨?_, ?_⟩
  · · decide +kernel
  · · decide +kernel

/-- Both branches model a rejection of the first supplied token. -/
def afterRejection (fixed : Bool) (v : ℚ) :=
  if 0 < remainingMass fixed then decision (secondTarget fixed) (prepare fixed true 1) v else -1

attribute [local simp] rejected_mass second_target afterRejection

theorem truncated_failure (v : ℚ) : afterRejection false v = -1 := by aesop (add safe TundraAudit.Pastree.rejected_mass)

attribute [-simp] raw_support second_target afterRejection

@[local simp] lemma fixed_after (v : ℚ) :
    afterRejection true v = decision (secondTarget true) (prepare true true 1) v := by
      have := @TundraAudit.Pastree.rejected_mass
      obtain ⟨thisa, thisb⟩ := this
      have fact1 : 0 < prepare true true 0 ∧ 0 < prepare true true 1 := by apply TundraAudit.Pastree.proposal_positive
      obtain ⟨fact1a, fact1b⟩ := fact1
      grind [TundraAudit.Pastree.afterRejection, TundraAudit.Pastree.decision, TundraAudit.Pastree.secondTarget, TundraAudit.Pastree.prepare, TundraAudit.Pastree.remainingMass, TundraAudit.Pastree.proposal_positive, TundraAudit.Pastree.proposal_truncation, TundraAudit.Pastree.raw_support]

attribute [local simp] valid_second
attribute [local grind =] fixed_after

theorem corrected_second (v : ℚ) (h : 0 ≤ v) (hv : v < 1) : afterRejection true v ≠ -1 := by
  intro h1
  aesop (add safe TundraAudit.Pastree.fixed_after)

lemma rejected_here (u : ℚ) (h : 1/3 ≤ u) (hu : u < 1) : firstRejected u := by rw [TundraAudit.Pastree.rejection_interval] <;> first | assumption | solve_by_elim (maxDepth := 3) | linarith

attribute [local aesop safe apply] rejected_here truncated_failure corrected_second specinfer_list_telescopes

/-- The validity statements are pointwise in the uniforms. The final
marginal averages over draws from the two raw proposal distributions. -/

theorem top_p_draft_truncation_bug_and_fix (u v : ℚ) (hu : 1/3 ≤ u) (hu' : u < 1)
    (hv : 0 ≤ v) (hv' : v < 1) (y : Fin 3) :
    firstRejected u ∧ afterRejection false v = -1 ∧ afterRejection true v ≠ -1 ∧
    marginal [prepare true true, prepare true true] (prepare true false) y = prepare true false y := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.Pastree.rejected_here <;> assumption
      · refine ⟨?_, ?_⟩
        · apply TundraAudit.Pastree.truncated_failure
        · refine ⟨?_, ?_⟩
          · intro h
            apply TundraAudit.Pastree.corrected_second <;> assumption
          · apply TundraAudit.Pastree.specinfer_list_telescopes

end Distribution

end TundraAudit.Pastree
