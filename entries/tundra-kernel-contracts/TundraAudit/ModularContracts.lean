-- SPDX-License-Identifier: MIT
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TundraAudit.Modular

section
/-! GGUF v3. Count limits are checked before the remaining-byte guards.
The arithmetic below uses mathematical integers represented by naturals. -/
abbrev entryFloor (kv tensors : ℕ) := 14 * kv + 25 * tensors
abbrev floorGuards (left kv tensors : ℕ) := kv ≤ left / 14 ∧ tensors ≤ left / 25

theorem manifest_limits_safe (k t : ℕ) (hk : k ≤ 2^16) (ht : t ≤ 2^20) :
    entryFloor k t ≤ 27131904 ∧ 27131904 < 2^64 := by
      refine ⟨?_, ?_⟩
      · linarith
      · omega

theorem manifest_limits_exact : entryFloor (2^16) (2^20) = 27131904 := by rfl

theorem header_no_wrap_below_threshold (left k t : ℕ) (hs : left < 2^63 + 17)
    (hg : floorGuards left k t) : entryFloor k t < 2^64 := by
      (
        have hg_1 := hg.left
        have hg_2 := hg.right
      )
      grind (splits := 4) (ematch := 3)

theorem header_wrap_threshold (left : ℕ) (h : 2^63 + 17 ≤ left) (hu : left < 2^64) :
    floorGuards left (left / 14) (left / 25) ∧
    2^64 ≤ entryFloor (left / 14) (left / 25) ∧
    entryFloor (left / 14) (left / 25) % (2^64) < left := by
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · (simp only [pow_succ] at *; first | omega | linarith | (ring_nf at *; omega))
        · grind (splits := 4) (ematch := 3)

theorem hostile_header_example :
    let left := 2^64 - 24
    floorGuards left (left / 14) (left / 25) ∧
    2^64 ≤ entryFloor (left / 14) (left / 25) ∧
    entryFloor (left / 14) (left / 25) % (2^64) < left := by
      intro left
      refine ⟨?_, ?_⟩
      · (dsimp +zetaDelta only at *; omega)
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

def data_offset (pos align : ℕ) := (pos + align - 1) / align * align

lemma division_window (x a : ℕ) (ha : 0 < a) :
    x / a * a ≤ x ∧ x < x / a * a + a := by
      refine ⟨?_, ?_⟩
      · exact Nat.div_mul_le_self x a
      · exact Nat.lt_div_mul_add ha

lemma offset_window (pos align : ℕ) (ha : 0 < align) :
    data_offset pos align ≤ pos + align - 1 ∧ pos + align - 1 < data_offset pos align + align := by apply TundraAudit.Modular.division_window; assumption

grind_pattern offset_window => data_offset pos align

lemma offset_dvd (pos align : ℕ) : align ∣ data_offset pos align := by apply Nat.dvd_mul_left
attribute [local simp] offset_dvd
lemma align_window_lower (pos align d : ℕ) (_ha : 0 < align)
    (hw : d ≤ pos + align - 1 ∧ pos + align - 1 < d + align) : pos ≤ d := by
      obtain ⟨hwa, hwb⟩ := hw
      omega

lemma align_window_upper (pos align d : ℕ) (_ha : 0 < align)
    (hw : d ≤ pos + align - 1 ∧ pos + align - 1 < d + align) : d < pos + align := by
      obtain ⟨hwa, hwb⟩ := hw
      omega

lemma offset_low (pos align : ℕ) (ha : 0 < align) : pos ≤ data_offset pos align := by exact TundraAudit.Modular.align_window_lower pos align (TundraAudit.Modular.data_offset pos align) ha (TundraAudit.Modular.offset_window pos align ha)

lemma offset_high (pos align : ℕ) (ha : 0 < align) : data_offset pos align < pos + align := by exact TundraAudit.Modular.align_window_upper pos align (TundraAudit.Modular.data_offset pos align) ha (TundraAudit.Modular.offset_window pos align ha)

theorem place_tensors_alignment (pos align : ℕ) (ha : 0 < align) :
    pos ≤ data_offset pos align ∧ data_offset pos align < pos + align ∧
    align ∣ data_offset pos align := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.Modular.offset_low; assumption
      · refine ⟨?_, ?_⟩
        · apply TundraAudit.Modular.offset_high; assumption
        · apply TundraAudit.Modular.offset_dvd

theorem tensor_slice_contained (file_size data off bytes : ℕ) (hd : data ≤ file_size)
    (ho : off ≤ file_size - data) (hb : bytes ≤ file_size - data - off) :
    data + off + bytes ≤ file_size := by omega

/-! Finding 3. Per-layer additive GGUF entries after parsing the decimal
suffix. Shape, payload, metadata and active-range checks are independent.
A canonical suffix has no leading zeroes. Type ids are F32=0 and BF16=30. -/
inductive DirectionName where
  | direction
  | direction_bf16
  | other
  deriving DecidableEq

open DirectionName

abbrev manifest_recognizes_cvec_tensor (name : DirectionName) (l : ℕ) :=
  name = direction ∧ l < 10^9

abbrev additive_loader_recognizes_cvec_tensor (name : DirectionName) (l layers : ℕ) :=
  (name = direction ∨ name = direction_bf16) ∧ l < 10^9 ∧ 1 ≤ l ∧ l < layers

abbrev goodType (name : DirectionName) (ty : ℕ) :=
  ty = 30 ∨ (name = direction ∧ ty = 0)

theorem cvec_bf16_manifest_loader_mismatch (l layers : ℕ)
    (hl : 1 ≤ l) (hu : l < layers) (hn : l < 10^9) :
    additive_loader_recognizes_cvec_tensor direction_bf16 l layers ∧
    ¬ manifest_recognizes_cvec_tensor direction_bf16 l := by
      refine ⟨?_, ?_⟩
      · (simp only [pow_succ] at *; grind)
      · intro h
        grind (splits := 4) (ematch := 3)

-- A homogeneous bank with the indicated set of layer suffixes.
abbrev collect_directions (name : DirectionName) (ls : Finset ℕ) :=
  ls.filter (fun l => name = direction ∧ l < 10^9)

abbrev load_bank (name : DirectionName) (ty layers : ℕ) (ls : Finset ℕ) :=
  ls.card > 0 ∧ goodType name ty ∧ ∀ l ∈ ls, additive_loader_recognizes_cvec_tensor name l layers

abbrev check_control_vector (layers : ℕ) (collected : Finset ℕ) :=
  collected.card > 0 ∧ ∀ l ∈ collected, l < layers

theorem bf16_collect_empty (ls : Finset ℕ) : collect_directions direction_bf16 ls = ∅ := by grind (splits := 4) (ematch := 3)

lemma bf16_layers (layers : ℕ) (hu : layers ≤ 10^9) :
    ∀ l ∈ Finset.Ico 1 layers, additive_loader_recognizes_cvec_tensor direction_bf16 l layers := by
      intro l h
      · (simp only [pow_succ] at *; grind)

lemma bf16_load (layers : ℕ) (hl : 1 < layers) (hu : layers ≤ 10^9) :
    load_bank direction_bf16 30 layers (Finset.Ico 1 layers) := by aesop (add safe TundraAudit.Modular.bf16_layers)

lemma bf16_missing_field (ls : Finset ℕ) (layers : ℕ) :
    ¬ check_control_vector layers (collect_directions direction_bf16 ls) := by simp

attribute [local simp] bf16_load bf16_collect_empty bf16_missing_field

theorem bf16_only_additive_rejected_by_manifest (layers : ℕ) (hl : 1 < layers) (hu : layers ≤ 10^9) :
    load_bank direction_bf16 30 layers (Finset.Ico 1 layers) ∧
    (Finset.Ico 1 layers).card = layers - 1 ∧ 0 < layers - 1 ∧
    collect_directions direction_bf16 (Finset.Ico 1 layers) = ∅ ∧
    ¬ check_control_vector layers (collect_directions direction_bf16 (Finset.Ico 1 layers)) := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.Modular.bf16_load <;> assumption
      · refine ⟨?_, ?_⟩
        · apply Nat.card_Ico
        · refine ⟨?_, ?_⟩
          · aesop (add safe TundraAudit.Modular.bf16_load)
          · refine ⟨?_, ?_⟩
            · apply TundraAudit.Modular.bf16_collect_empty
            · intro h
              apply TundraAudit.Modular.bf16_missing_field <;> assumption

lemma collect_zero : collect_directions direction {0} = {0} := by simp

theorem layer0_accepted_by_manifest_rejected_by_loader (layers : ℕ) (hl : 0 < layers) :
    check_control_vector layers (collect_directions direction {0}) ∧
    ¬ load_bank direction 0 layers {0} := by
      refine ⟨?_, ?_⟩
      · rw [TundraAudit.Modular.collect_zero]
        aesop (add safe TundraAudit.Modular.collect_zero)
      · intro h
        aesop (add safe TundraAudit.Modular.collect_zero)

-- Proposed cold-path test for a canonical, one-dimensional additive entry.
abbrev repaired_entry (name : DirectionName) (l layers ty : ℕ) :=
  0 < l ∧ l < layers ∧ l < 10^9 ∧
  ((name = direction ∧ (ty = 0 ∨ ty = 30)) ∨ (name = direction_bf16 ∧ ty = 30))

theorem unified_cvec_schema_sound (name : DirectionName) (l layers ty : ℕ) :
    repaired_entry name l layers ty ↔
    additive_loader_recognizes_cvec_tensor name l layers ∧ goodType name ty := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · cases name <;> grind []
        · cases name <;> grind []
      · intro h
        obtain ⟨ha, hb⟩ := h
        cases name <;> grind []

/-! Hybrid topology, before any explicit device-list override. -/
abbrev Degree (d : ℕ) := d = 1 ∨ d = 2 ∨ d = 4
def world_size (tp ep : ℕ) := if tp * ep ≤ 4 then tp * ep else max tp ep
abbrev tp_group (tp r i : ℕ) := r - r % tp + i
abbrev ep_group (world ep r j : ℕ) := r % (world / ep) + j * (world / ep)

abbrev Layout (d w : ℕ) :=
  (d = 1 ∧ (w = 1 ∨ w = 2 ∨ w = 4)) ∨ (d = 2 ∧ (w = 2 ∨ w = 4)) ∨ (d = 4 ∧ w = 4)

lemma world_one (ep : ℕ) (he : Degree ep) : world_size 1 ep = ep := by aesop (add safe TundraAudit.Modular.world_size)

lemma world_two (ep : ℕ) (he : Degree ep) : world_size 2 ep = if ep = 1 then 2 else 4 := by aesop (add safe TundraAudit.Modular.world_size)

lemma world_four (ep : ℕ) (he : Degree ep) : world_size 4 ep = 4 := by aesop (add safe TundraAudit.Modular.world_size)

attribute [local grind =] world_one world_two world_four

lemma tp_layout (tp ep : ℕ) (ht : Degree tp) (he : Degree ep) :
    Layout tp (world_size tp ep) := by aesop (add safe TundraAudit.Modular.world_one)

lemma ep_layout (tp ep : ℕ) (ht : Degree tp) (he : Degree ep) :
    Layout ep (world_size tp ep) := by aesop (add safe TundraAudit.Modular.world_one)

lemma tp_in_world (tp w r i : ℕ) (h : Layout tp w) (hr : r < w) (hi : i < tp) :
    tp_group tp r i < w := by grind (splits := 4) (ematch := 3)

lemma ep_in_world (ep w r j : ℕ) (h : Layout ep w) (hr : r < w) (hj : j < ep) :
    ep_group w ep r j < w := by grind (splits := 4) (ematch := 3)

lemma ep_stride (ep w : ℕ) (h : Layout ep w) : 0 < w / ep := by grind (splits := 4) (ematch := 3)

lemma ep_inverse (ep w r : ℕ) (h : Layout ep w) (hr : r < w) :
    r / (w / ep) < ep ∧ ep_group w ep r (r / (w / ep)) = r := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

theorem tp_member_bound (tp ep r i : ℕ) (ht : Degree tp) (he : Degree ep)
    (hr : r < world_size tp ep) (hi : i < tp) : tp_group tp r i < world_size tp ep := by aesop (add safe TundraAudit.Modular.tp_in_world)

theorem ep_member_bound (tp ep r j : ℕ) (ht : Degree tp) (he : Degree ep)
    (hr : r < world_size tp ep) (hj : j < ep) :
    ep_group (world_size tp ep) ep r j < world_size tp ep := by aesop (add safe TundraAudit.Modular.ep_in_world)

theorem tp_distinct (tp r i j : ℕ) (h : i ≠ j) : tp_group tp r i ≠ tp_group tp r j := by
  intro h1
  grind (splits := 4) (ematch := 3)

grind_pattern ep_layout => world_size tp ep

lemma ep_injective (w ep r i j : ℕ) (hs : Layout ep w) (h : i ≠ j) :
    ep_group w ep r i ≠ ep_group w ep r j := by
      intro h1
      aesop (add safe TundraAudit.Modular.ep_group)

attribute [local aesop safe apply] ep_layout ep_injective ep_inverse

theorem ep_distinct (tp ep r i j : ℕ) (ht : Degree tp) (he : Degree ep) (h : i ≠ j) :
    ep_group (world_size tp ep) ep r i ≠ ep_group (world_size tp ep) ep r j := by
      intro h1
      have := @TundraAudit.Modular.ep_injective
      have := @TundraAudit.Modular.ep_layout
      have := @TundraAudit.Modular.ep_group
      grind (splits := 4) (ematch := 3)

theorem tp_self (tp r : ℕ) (ht : Degree tp) :
    r % tp < tp ∧ tp_group tp r (r % tp) = r := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

theorem ep_self (tp ep r : ℕ) (ht : Degree tp) (he : Degree ep) (hr : r < world_size tp ep) :
    r / (world_size tp ep / ep) < ep ∧
    ep_group (world_size tp ep) ep r (r / (world_size tp ep / ep)) = r := by
      refine ⟨?_, ?_⟩
      · have h_inst := TundraAudit.Modular.tp_layout tp tp ht ht
        have h_inst1 := TundraAudit.Modular.world_one tp ht
        have h_inst2 := TundraAudit.Modular.world_four tp ht
        have h_inst3 := TundraAudit.Modular.world_two tp ht
        have := @TundraAudit.Modular.ep_inverse
        have := @TundraAudit.Modular.ep_layout
        have := @TundraAudit.Modular.ep_group
        norm_num [*]
      · have h_inst := TundraAudit.Modular.world_one tp ht
        rw [TundraAudit.Modular.ep_group]
        exact Nat.mod_add_div' r (TundraAudit.Modular.world_size tp ep / ep)

abbrev gridRank (r s : ℕ) := r - r % 2 + s % 2

theorem grid_world : world_size 2 2 = 4 := by rfl

theorem overlay_world : world_size 4 4 = 4 := by rfl

theorem asymmetric_world : world_size 2 4 = 4 := by rfl

theorem grid_tp_coordinate (r s : ℕ) :
    tp_group 2 r (s % 2) = gridRank r s := by rfl

theorem grid_intersection (r s : ℕ) (hr : r < 4) :
    gridRank r s < 4 ∧ r / 2 < 2 ∧ s % 2 < 2 ∧
    ep_group 4 2 s (r / 2) = gridRank r s := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.Modular.tp_in_world <;> omega
      · refine ⟨?_, ?_⟩
        · omega
        · refine ⟨?_, ?_⟩
          · omega
          · grind (splits := 4) (ematch := 3)

theorem grid_common_rank (r s i j : ℕ) (hi : i < 2) (hj : j < 2)
    (h : tp_group 2 r i = ep_group 4 2 s j) : tp_group 2 r i = gridRank r s := by grind (splits := 4) (ematch := 3)

theorem shared_overlay (r i : ℕ) (hr : r < 4) :
    tp_group 4 r i = i ∧ ep_group 4 4 r i = i := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

theorem asymmetric_subset (r i : ℕ) (hr : r < 4) (hi : i < 2) :
    tp_group 2 r i < 4 ∧ ep_group 4 4 r (tp_group 2 r i) = tp_group 2 r i := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

abbrev tpPeers (tp r : ℕ) := (Finset.range tp).image (tp_group tp r)
abbrev epPeers (w ep r : ℕ) := (Finset.range ep).image (ep_group w ep r)

lemma tp_injective (tp r : ℕ) : Function.Injective (tp_group tp r) := by simp [Function.Injective]

lemma tp_image_card (tp r : ℕ) : (tpPeers tp r).card = (Finset.range tp).card := by simp only [Finset.card_image_of_injective, TundraAudit.Modular.tp_injective]

lemma tp_card (tp r : ℕ) : (tpPeers tp r).card = tp := by simp only [TundraAudit.Modular.tp_image_card, Finset.card_range]

lemma asymmetric_inclusion (r : ℕ) (hr : r < 4) : tpPeers 2 r ⊆ epPeers 4 4 r := by grind (splits := 4) (ematch := 3)

lemma asymmetric_intersection (r : ℕ) (hr : r < 4) :
    tpPeers 2 r ∩ epPeers 4 4 r = tpPeers 2 r := by aesop (add safe TundraAudit.Modular.asymmetric_inclusion)

attribute [local simp] asymmetric_intersection tp_card

theorem asymmetric_intersection_card (r : ℕ) (hr : r < 4) :
    (tpPeers 2 r ∩ epPeers 4 4 r).card = 2 := by aesop (add safe TundraAudit.Modular.asymmetric_intersection)

end

section Recurrence
/-! MODULAR_ARCHITECTURE.md, recurrent forward pass. A trace occurrence is
a (block, pass) pair. Prefix and suffix blocks have one occurrence each.
The core is ordered first by pass and then by physical block. -/
structure LoopPlan where
  core_begin : ℕ
  core_end : ℕ
  passes : ℕ

abbrev LoopPlan.loops (p : LoopPlan) := p.passes > 1 ∧ p.core_end > p.core_begin
abbrev LoopPlan.visits (p : LoopPlan) (l : ℕ) :=
  if (p.passes > 1 ∧ p.core_end > p.core_begin) ∧ p.core_begin ≤ l ∧ l < p.core_end
  then p.passes else 1

abbrev Compatible (p : LoopPlan) (layers maxPasses : ℕ) :=
  p.core_begin < p.core_end ∧ p.core_end ≤ layers ∧ 1 ≤ p.passes ∧ p.passes ≤ maxPasses

abbrev tracePasses (p : LoopPlan) (l : ℕ) :=
  if l ∈ Finset.Ico p.core_begin p.core_end then Finset.range p.passes else {0}

theorem loop_exact_visits (p : LoopPlan) (l : ℕ) (hp : 1 ≤ p.passes) :
    (tracePasses p l).card = p.visits l := by grind (splits := 4) (ematch := 3)

theorem loop_stock (p : LoopPlan) (h : p.passes = 1) (l : ℕ) :
    ¬ p.loops ∧ p.visits l = 1 := by
      refine ⟨?_, ?_⟩
      · intro h1
        omega
      · norm_num [*]

theorem stock_steps (p : LoopPlan) (h : p.passes = 1) (layers : ℕ) :
    (∑ l ∈ Finset.range layers, p.visits l) = layers := by
      symm
      refine Eq.trans (Finset.card_range layers).symm ?_
      refine Eq.trans (Finset.card_eq_sum_ones (Finset.range layers)) ?_
      refine Finset.sum_congr rfl fun n hn => ?_
      (try simp_all)

lemma visit_indicator (p : LoopPlan) (hp : 1 ≤ p.passes) (l : ℕ) :
    p.visits l = 1 + (if l ∈ Finset.Ico p.core_begin p.core_end then p.passes - 1 else 0) := by grind

lemma core_inter (b e n : ℕ) (h : e ≤ n) :
    Finset.range n ∩ Finset.Ico b e = Finset.Ico b e := by grind (splits := 4) (ematch := 3)

lemma extra_inter (b e n x : ℕ) :
    (∑ l ∈ Finset.range n, if l ∈ Finset.Ico b e then x else 0) =
    ∑ _l ∈ Finset.range n ∩ Finset.Ico b e, x := by apply Finset.sum_ite_mem

attribute [local simp] core_inter

lemma constant_core (b e x : ℕ) :
    (∑ _l ∈ Finset.Ico b e, x) = x * (e - b) := by simp [Nat.mul_comm]

attribute [local simp] constant_core
grind_pattern core_inter => Finset.range n ∩ Finset.Ico b e
grind_pattern constant_core => x * (e - b)

lemma intersection_count (b e n x : ℕ) (h : e ≤ n) :
    (∑ _l ∈ Finset.range n ∩ Finset.Ico b e, x) = x * (e - b) := by grind (splits := 4) (ematch := 3)

def extraTotal (b e n x : ℕ) :=
  ∑ l ∈ Finset.range n, if l ∈ Finset.Ico b e then x else 0

lemma total_inter (b e n x : ℕ) :
    extraTotal b e n x = ∑ _l ∈ Finset.range n ∩ Finset.Ico b e, x := by apply Finset.sum_ite_mem
grind_pattern total_inter => extraTotal b e n x
grind_pattern intersection_count => extraTotal b e n x
attribute [local simp] total_inter
attribute [local simp] intersection_count

lemma extra_count (b e n x : ℕ) (h : e ≤ n) :
    extraTotal b e n x = x * (e - b) := by
      rw [TundraAudit.Modular.total_inter]
      apply TundraAudit.Modular.intersection_count; assumption

lemma visit_sum (p : LoopPlan) (hp : 1 ≤ p.passes) (n : ℕ) :
    (∑ l ∈ Finset.range n, p.visits l) =
    ∑ l ∈ Finset.range n, (1 + (if l ∈ Finset.Ico p.core_begin p.core_end then p.passes - 1 else 0)) := by exact Finset.sum_congr rfl fun l _ => by grind

lemma sum_base (n : ℕ) (f : ℕ → ℕ) :
    (∑ l ∈ Finset.range n, (1 + f l)) = n + ∑ l ∈ Finset.range n, f l := by simp [Finset.sum_add_distrib]

lemma with_extra (p : LoopPlan) (n : ℕ) :
    (∑ l ∈ Finset.range n, (1 + (if l ∈ Finset.Ico p.core_begin p.core_end then p.passes - 1 else 0))) =
      n + extraTotal p.core_begin p.core_end n (p.passes - 1) := by apply TundraAudit.Modular.sum_base

lemma total_indicator (p : LoopPlan) (n : ℕ) (hp : 1 ≤ p.passes) :
    (∑ l ∈ Finset.range n, p.visits l) = n + extraTotal p.core_begin p.core_end n (p.passes - 1) := by linarith [TundraAudit.Modular.visit_sum p hp n, TundraAudit.Modular.with_extra p n]

lemma plan_extra (p : LoopPlan) (n : ℕ) (he : p.core_end ≤ n) :
    extraTotal p.core_begin p.core_end n (p.passes - 1) =
      (p.passes - 1) * (p.core_end - p.core_begin) := by apply TundraAudit.Modular.extra_count; assumption

attribute [local grind =] extra_count
attribute [local simp] total_indicator plan_extra

lemma loop_count (p : LoopPlan) (n : ℕ) (hp : 1 ≤ p.passes) (he : p.core_end ≤ n) :
    (∑ l ∈ Finset.range n, p.visits l) = n + (p.passes - 1) * (p.core_end - p.core_begin) := by linarith [TundraAudit.Modular.total_indicator p n hp, TundraAudit.Modular.plan_extra p n he]

theorem loop_total_steps (p : LoopPlan) (n maxPasses : ℕ) (h : Compatible p n maxPasses) :
    (∑ l ∈ Finset.range n, p.visits l) = n + (p.passes - 1) * (p.core_end - p.core_begin) := by
      (
        have h_2 := h.right.left
        have h_3 := h.right.right.left
      )
      apply TundraAudit.Modular.loop_count <;> assumption

abbrev coreTime (p : LoopPlan) (pass l : ℕ) :=
  p.core_begin + pass * (p.core_end - p.core_begin) + (l - p.core_begin)

-- r.rows starts at zero on reset and changes only at the anchor write.
abbrev anchorRows (p : LoopPlan) (tokens t : ℕ) :=
  if p.core_begin < t then tokens else 0

lemma positive_elapsed (p : LoopPlan) (pass l : ℕ) (hp : 1 ≤ pass)
    (hb : p.core_begin ≤ l) (he : l < p.core_end) :
    0 < pass * (p.core_end - p.core_begin) := by
      have := Nat.mul_le_mul_right (p.core_end - p.core_begin) (show 1 ≤ pass by omega)
      omega

theorem anchor_precedes (p : LoopPlan) (pass l : ℕ) (hp : 1 ≤ pass)
    (hb : p.core_begin ≤ l) (he : l < p.core_end) :
    p.core_begin < p.core_begin + pass * (p.core_end - p.core_begin) + (l - p.core_begin) := by linarith [TundraAudit.Modular.positive_elapsed p pass l hp hb he]

attribute [local simp] anchor_precedes

theorem looped_anchor_present (p : LoopPlan) (pass l tokens : ℕ) (hp : 1 ≤ pass)
    (hb : p.core_begin ≤ l) (he : l < p.core_end) :
    anchorRows p tokens (p.core_begin + pass * (p.core_end - p.core_begin) + (l - p.core_begin)) = tokens := by aesop (add safe TundraAudit.Modular.anchor_precedes)

lemma end_of_pass (p : LoopPlan) (pass : ℕ) (hp : pass < p.passes) :
    pass * (p.core_end - p.core_begin) + (p.core_end - p.core_begin) ≤
    p.passes * (p.core_end - p.core_begin) := by
      have key0 := Nat.mul_le_mul_right (p.core_end - p.core_begin) hp
      linarith only [key0, hp]

lemma finish_before (b e l x y : ℕ) (hb : b ≤ l) (he : l < e)
    (h : x + (e - b) ≤ y) : b + x + (l-b) < b + y := by omega

grind_pattern end_of_pass => pass * (p.core_end - p.core_begin)

theorem core_terminates (p : LoopPlan) (pass l : ℕ) (hp : pass < p.passes)
    (hb : p.core_begin ≤ l) (he : l < p.core_end) :
    p.core_begin + pass * (p.core_end - p.core_begin) + (l - p.core_begin) < p.core_begin + p.passes * (p.core_end - p.core_begin) := by exact TundraAudit.Modular.finish_before p.core_begin p.core_end l (pass * (p.core_end - p.core_begin)) (p.passes * (p.core_end - p.core_begin)) hb he (TundraAudit.Modular.end_of_pass p pass hp)

end Recurrence

section Hooks
/-! HookChain. Plugin identities are natural numbers. The singleton table
contains the four single-owner hooks. Control IDs are stored in attach order.
The mask, count and merged layer set are derived fields of the state. -/
abbrev PluginKind := Fin 5
def predictor : PluginKind := 0
def controlVector : PluginKind := 1
def specDrafter : PluginKind := 2
def router : PluginKind := 3
def loopedAdapter : PluginKind := 4
abbrev hook_bit (k : PluginKind) : ℕ := 1 <<< k.val

lemma hook_power (a : PluginKind) : hook_bit a = 2 ^ a.val := by simp [Nat.shiftLeft_eq]

lemma distinct_powers (i j : ℕ) (h : i ≠ j) : (2^i &&& 2^j : ℕ) = 0 := by
  rw [Nat.and_two_pow]
  aesop (add safe Nat.and_two_pow)

attribute [local simp] hook_power distinct_powers
attribute [local grind =] hook_power distinct_powers

theorem hook_bits_orthogonal (a b : PluginKind) (h : a ≠ b) : (hook_bit a &&& hook_bit b) = 0 := by grind (splits := 4) (ematch := 3)

theorem hook_bits_values : hook_bit predictor = 1 ∧ hook_bit controlVector = 2 ∧
    hook_bit specDrafter = 4 ∧ hook_bit router = 8 ∧ hook_bit loopedAdapter = 16 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · rfl
          · refine ⟨?_, ?_⟩
            · rfl
            · rfl

abbrev LayerSet := Finset (Fin 256)
abbrev merge (a b : LayerSet) := a ∪ b

theorem layer_address (l : Fin 256) :
    l.val / 64 < 4 ∧ l.val % 64 < 64 ∧ 64 * (l.val / 64) + l.val % 64 = l.val := by
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · omega
        · omega

theorem layer_merge (a b : LayerSet) (l : Fin 256) :
    l ∈ merge a b ↔ l ∈ a ∨ l ∈ b := by
      constructor
      · intro h
        exact Set.mem_or_mem_of_mem_union ((Set.mem_union l ↑a ↑b).mpr (Finset.mem_union.mp h))
      · intro h
        grind (splits := 4) (ematch := 3)

theorem merge_idempotent (a : LayerSet) : merge a a = a := by norm_num

structure HookChain where
  single : PluginKind → Option ℕ
  controls : List ℕ

abbrev clear : HookChain := ⟨fun _ => none, []⟩
abbrev control_count (c : HookChain) := c.controls.length
abbrev control_layers (c : HookChain) (each : ℕ → LayerSet) (l : Fin 256) :=
  ∃ id ∈ c.controls, l ∈ each id

abbrev active (c : HookChain) (k : PluginKind) : Bool :=
  if k = controlVector then decide (control_count c > 0) else (c.single k).isSome

-- Nat.bit prepends the low bit, so the five fields occupy bits 0 through 4.
abbrev maskWord (a b d r l : Bool) : ℕ :=
  Nat.bit a (Nat.bit b (Nat.bit d (Nat.bit r (Nat.bit l 0))))

abbrev mask (c : HookChain) :=
  maskWord (active c predictor) (active c controlVector) (active c specDrafter)
    (active c router) (active c loopedAdapter)

attribute [local simp] Nat.testBit_bit_succ Nat.testBit_bit_zero

lemma mask_word_control (a b d r l : Bool) : (maskWord a b d r l).testBit 1 = b := by simp only [Nat.testBit_bit_succ, Nat.testBit_bit_zero]

theorem mask_word_bits (a b d r l : Bool) :
    (maskWord a b d r l).testBit 0 = a ∧ (maskWord a b d r l).testBit 1 = b ∧
    (maskWord a b d r l).testBit 2 = d ∧ (maskWord a b d r l).testBit 3 = r ∧
    (maskWord a b d r l).testBit 4 = l := by simp

theorem clear_mask : mask clear = 0 := by rfl

theorem clear_no_dispatch (k : PluginKind) : mask clear &&& hook_bit k = 0 := by apply Nat.zero_and

abbrev attachSingle (c : HookChain) (k : PluginKind) (id : ℕ) : HookChain :=
  if k = controlVector ∨ c.single k ≠ none then c
  else {c with single := fun j => if j = k then some id else c.single j}

abbrev detachSingle (c : HookChain) (k : PluginKind) (id : ℕ) : HookChain :=
  if k = controlVector ∨ c.single k ≠ some id then c
  else {c with single := fun j => if j = k then none else c.single j}

theorem attach_single_active (c : HookChain) (k : PluginKind) (id : ℕ)
    (hk : k ≠ controlVector) (h : c.single k = none) :
    active (attachSingle c k id) k = true := by grind (splits := 4) (ematch := 3)

theorem attach_single_occupied (c : HookChain) (k : PluginKind) (id : ℕ)
    (h : c.single k ≠ none) : attachSingle c k id = c := by norm_num [*]

theorem detach_single_inactive (c : HookChain) (k : PluginKind) (id : ℕ)
    (hk : k ≠ controlVector) (h : c.single k = some id) :
    active (detachSingle c k id) k = false := by grind (splits := 4) (ematch := 3)

theorem other_hooks_unchanged (c : HookChain) (k j : PluginKind) (id : ℕ) (h : j ≠ k) :
    active (attachSingle c k id) j = active c j ∧ active (detachSingle c k id) j = active c j := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

abbrev attachControl (c : HookChain) (id : ℕ) : HookChain :=
  if id ∈ c.controls ∨ 4 ≤ control_count c then c else {c with controls := c.controls ++ [id]}

abbrev detachControl (c : HookChain) (id : ℕ) : HookChain :=
  {c with controls := c.controls.erase id}

theorem attach_control_reject (c : HookChain) (id : ℕ) (h : id ∈ c.controls ∨ 4 ≤ control_count c) :
    attachControl c id = c := by norm_num [*]

theorem attach_control_count (c : HookChain) (id : ℕ) (h : id ∉ c.controls) (hc : control_count c < 4) :
    control_count (attachControl c id) = control_count c + 1 ∧
    (attachControl c id).controls = c.controls ++ [id] := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

theorem detach_control_count (c : HookChain) (id : ℕ) (h : id ∈ c.controls) :
    control_count (detachControl c id) = control_count c - 1 := by exact List.length_erase_of_mem ‹_›

theorem detach_preserves_order (c : HookChain) (id : ℕ) :
    (detachControl c id).controls.Sublist c.controls := by exact List.erase_sublist

theorem remaining_controls (c : HookChain) (id j : ℕ) (hn : c.controls.Nodup) :
    j ∈ (detachControl c id).controls ↔ j ≠ id ∧ j ∈ c.controls := by exact List.Nodup.mem_erase_iff ‹_›

lemma append_union (xs : List ℕ) (each : ℕ → LayerSet) (id : ℕ) (l : Fin 256) :
    (∃ j ∈ xs ++ [id], l ∈ each j) ↔ (∃ j ∈ xs, l ∈ each j) ∨ l ∈ each id := by simp

attribute [local simp] append_union attachControl control_layers

theorem attach_layer_union (c : HookChain) (each : ℕ → LayerSet) (id : ℕ) (l : Fin 256)
    (h : id ∉ c.controls) (hc : control_count c < 4) :
    control_layers (attachControl c id) each l ↔ control_layers c each l ∨ l ∈ each id := by
  simp [h, Nat.not_le.mpr hc]

theorem detach_layer_union (c : HookChain) (each : ℕ → LayerSet) (id : ℕ) (l : Fin 256)
    (hn : c.controls.Nodup) :
    control_layers (detachControl c id) each l ↔ ∃ j, (j ≠ id ∧ j ∈ c.controls) ∧ l ∈ each j := by
  simp only [control_layers, hn.mem_erase_iff]

attribute [local simp] mask_word_control mask active

theorem control_mask_exact (c : HookChain) :
    (mask c).testBit 1 = decide (control_count c > 0) := by apply TundraAudit.Modular.mask_word_control

lemma control_positive (c : HookChain) (id : ℕ) (h : id ∈ c.controls) :
    0 < control_count c := by exact List.length_pos_of_mem ‹_›

def controlBitAfterDetach (c : HookChain) (id : ℕ) :=
  (mask (detachControl c id)).testBit 1

lemma bit_after_detach (c : HookChain) (id : ℕ) :
    controlBitAfterDetach c id = decide (control_count (detachControl c id) > 0) := by apply TundraAudit.Modular.control_mask_exact

grind_pattern control_positive => controlBitAfterDetach c id
grind_pattern detach_control_count => controlBitAfterDetach c id
attribute [local grind =] bit_after_detach
attribute [local simp] control_mask_exact detach_control_count
lemma last_bit_arithmetic (n : ℕ) (h : 0 < n) :
    decide (n - 1 > 0) = false ↔ n = 1 := by
      constructor
      · intro h1
        grind (splits := 4) (ematch := 3)
      · intro h1
        subst h1
        rfl

lemma bit_decrement (c : HookChain) (id : ℕ) (h : id ∈ c.controls) :
    controlBitAfterDetach c id = decide (control_count c - 1 > 0) := by
      rw [TundraAudit.Modular.bit_after_detach]
      aesop (add safe TundraAudit.Modular.bit_after_detach)

attribute [local simp] bit_decrement last_bit_arithmetic

theorem last_control_clears (c : HookChain) (id : ℕ) (h : id ∈ c.controls) :
    controlBitAfterDetach c id = false ↔ control_count c = 1 := by
      constructor
      · intro h1
        have h_inst2 := TundraAudit.Modular.control_positive c id h
        refine (TundraAudit.Modular.last_bit_arithmetic (TundraAudit.Modular.control_count c) h_inst2).mp (Finset.mem_singleton.mp (Finset.singleton_subset_iff.mp ?_))
        aesop (add safe TundraAudit.Modular.bit_decrement)
      · intro h1
        aesop (add safe TundraAudit.Modular.bit_decrement)

inductive RouterAction where
  | unchanged | biased | selected
  deriving DecidableEq

open RouterAction
abbrev dispatch_router (a : RouterAction) (ids weights : Bool) :=
  if a = selected ∧ (ids = false ∨ weights = false) then biased else a

theorem router_downgrade (ids weights : Bool) (h : ids = false ∨ weights = false) :
    dispatch_router selected ids weights = biased := by norm_num [*]

theorem router_selected_safe (a : RouterAction) (ids weights : Bool)
    (h : dispatch_router a ids weights = selected) : ids = true ∧ weights = true := by
      refine ⟨?_, ?_⟩
      · grind (splits := 4) (ematch := 3)
      · grind (splits := 4) (ematch := 3)

end Hooks

section Shards
/-! strata::tp::split for row-parallel tensors. All cuts are in whole
quantization blocks. A block comprises the same number of bytes in each
row. Equal cuts are intentional when there are fewer blocks than ranks. -/
def cut (blocks ranks i : ℕ) := i * (blocks / ranks) + min i (blocks % ranks)
abbrev share (blocks ranks i : ℕ) :=
  blocks / ranks + if i < blocks % ranks then 1 else 0
abbrev firstCol (cols block ranks i : ℕ) := cut (cols / block) ranks i * block
abbrev countCol (cols block ranks i : ℕ) := share (cols / block) ranks i * block

theorem first_cut (blocks ranks : ℕ) : cut blocks ranks 0 = 0 := by simp [TundraAudit.Modular.cut]

lemma all_tail (blocks ranks : ℕ) (hr : 0 < ranks) :
    min ranks (blocks % ranks) = blocks % ranks := by
      apply _root_.min_eq_right
      have h_inst := Nat.mod_lt (blocks % ranks) hr
      have h_inst1 := Nat.mod_lt 0 hr
      have h_inst2 := Nat.mod_lt 1 hr
      have h_inst3 := Nat.mod_lt 2 hr
      have h_inst4 := Nat.mod_lt blocks hr
      linarith [Nat.mod_lt ranks h_inst1]

theorem last_cut (blocks ranks : ℕ) (hr : 0 < ranks) : cut blocks ranks ranks = blocks := by
  rw [TundraAudit.Modular.cut]
  have h_inst := TundraAudit.Modular.all_tail (blocks % ranks) ranks hr
  aesop (add safe Nat.div_add_mod)

lemma tail_increment (i t : ℕ) :
    min (i+1) t = min i t + (if i < t then 1 else 0) := by grind

lemma split_step (i q t : ℕ) :
    (i+1)*q + min (i+1) t = (i*q + min i t) + (q + if i < t then 1 else 0) := by grind

theorem cut_step (blocks ranks i : ℕ) : cut blocks ranks (i+1) = cut blocks ranks i + share blocks ranks i := by apply TundraAudit.Modular.split_step

lemma cut_le_succ (blocks ranks i : ℕ) : cut blocks ranks i ≤ cut blocks ranks (i+1) := by simp [TundraAudit.Modular.cut_step]

lemma cut_mono (blocks ranks : ℕ) : Monotone (cut blocks ranks) := by
  apply _root_.monotone_nat_of_le_succ
  intro n
  apply TundraAudit.Modular.cut_le_succ

attribute [local simp] first_cut last_cut cut_step

lemma blocks_to_cols (cols block : ℕ) (hd : block ∣ cols) : cols / block * block = cols := by exact Nat.div_mul_cancel ‹_›

attribute [local simp] firstCol blocks_to_cols

theorem shard_endpoints (cols block ranks : ℕ) (hd : block ∣ cols) (hr : 0 < ranks) :
    firstCol cols block ranks 0 = 0 ∧ firstCol cols block ranks ranks = cols := by
      refine ⟨?_, ?_⟩
      · simp
      · aesop (add safe TundraAudit.Modular.blocks_to_cols)

theorem shard_contiguous (cols block ranks i : ℕ) :
    firstCol cols block ranks i + countCol cols block ranks i = firstCol cols block ranks (i+1) := by simp only [TundraAudit.Modular.cut_step, Nat.add_mul, TundraAudit.Modular.firstCol]

theorem shard_aligned (cols block ranks i : ℕ) :
    block ∣ firstCol cols block ranks i ∧ block ∣ countCol cols block ranks i := by simp

lemma cut_order (blocks ranks i j : ℕ) (h : i ≤ j) :
    cut blocks ranks i ≤ cut blocks ranks j := by apply TundraAudit.Modular.cut_mono; assumption

lemma first_mono (cols block ranks i j : ℕ) (h : i ≤ j) :
    firstCol cols block ranks i ≤ firstCol cols block ranks j := by exact Nat.mul_le_mul_right block (TundraAudit.Modular.cut_order (cols / block) ranks i j h)

attribute [local simp] shard_contiguous

theorem shard_nonoverlap (cols block ranks i j : ℕ) (h : i < j) :
    firstCol cols block ranks i + countCol cols block ranks i ≤ firstCol cols block ranks j := by
      rw [TundraAudit.Modular.shard_contiguous]
      apply TundraAudit.Modular.first_mono; assumption

attribute [local aesop safe apply] first_cut cut_step

lemma share_prefix (blocks ranks n : ℕ) :
    (∑ i ∈ Finset.range n, share blocks ranks i) = cut blocks ranks n := by aesop (add safe Finset.sum_range_induction)

attribute [local simp] share_prefix

theorem share_conservation (blocks ranks : ℕ) (hr : 0 < ranks) :
    (∑ i ∈ Finset.range ranks, share blocks ranks i) = blocks := by aesop (add safe TundraAudit.Modular.share_prefix)

abbrev shard_bytes (cols block ranks rows blockBytes i : ℕ) :=
  share (cols / block) ranks i * (rows * blockBytes)

lemma shard_byte_sum (cols block ranks rows blockBytes : ℕ) :
    (∑ i ∈ Finset.range ranks, shard_bytes cols block ranks rows blockBytes i) =
    (∑ i ∈ Finset.range ranks, share (cols / block) ranks i) * (rows * blockBytes) := by simp only [Finset.sum_mul]

attribute [local simp] shard_byte_sum share_conservation

theorem shard_byte_conservation (cols block ranks rows blockBytes : ℕ) (hr : 0 < ranks) :
    (∑ i ∈ Finset.range ranks, shard_bytes cols block ranks rows blockBytes i) =
    (cols / block) * (rows * blockBytes) := by aesop (add safe TundraAudit.Modular.share_conservation)

end Shards

/-! The repaired entry check extends to mixed additive banks. Entries here
have canonical suffixes and valid one-dimensional payloads. -/
structure AddEntry where
  name : DirectionName
  layer : ℕ
  dtype : ℕ

abbrev repairedBank (ls : List AddEntry) (n : ℕ) :=
  ls ≠ [] ∧ ∀ e ∈ ls, repaired_entry e.name e.layer n e.dtype
abbrev loaderBank (ls : List AddEntry) (n : ℕ) :=
  ls ≠ [] ∧ ∀ e ∈ ls, additive_loader_recognizes_cvec_tensor e.name e.layer n ∧ goodType e.name e.dtype

attribute [local simp] unified_cvec_schema_sound

theorem unified_additive_bank (ls : List AddEntry) (n : ℕ) :
    repairedBank ls n ↔ loaderBank ls n := by simp only [TundraAudit.Modular.unified_cvec_schema_sound, TundraAudit.Modular.repairedBank]

end TundraAudit.Modular
