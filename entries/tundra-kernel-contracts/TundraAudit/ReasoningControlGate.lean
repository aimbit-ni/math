-- SPDX-License-Identifier: MIT
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Exact-rational model of the additive gate. Protocol constants and exits
are the built-in defaults, before any GGUF delimiter overrides. The state
projection retains the fields used for future scaling and clean closure. -/
namespace TundraAudit.ReasoningGate

def kMuseBosId : ℤ := 200000
def kMuseEndOfTextId : ℤ := 200001
def kMuseEomId : ℤ := 200007
def kMuseEotId : ℤ := 200008
def kMuseStartId : ℤ := 200022
def kMuseMessageId : ℤ := 200023
def kMuseAssistantId : ℤ := 140680
def kMuseSpaceToId : ℤ := 328
def kMuseToId : ℤ := 661
def kMuseEqSelfId : ℤ := 19669
def kMuseEqUserId : ℤ := 76976
def kQwenThinkOpenId : ℤ := 248068
def kQwenThinkCloseId : ℤ := 248069
def kInkMessageModelId : ℤ := 200001
def kInkContentTextId : ℤ := 200004
def kInkEndSamplingId : ℤ := 200006
def kInkContentThinkId : ℤ := 200008
def kInkEndMessageId : ℤ := 200010
def kInkContentToolJsonId : ℤ := 200049
def kInkContentToolTextId : ℤ := 200057
def kMistralThinkOpenId : ℤ := 34
def kMistralThinkCloseId : ℤ := 35

inductive Dialect where
  | MuseAtem | QwenThink | InklingChannel | MistralThink
  deriving DecidableEq

inductive GateMode where
  | Think | Always
  deriving DecidableEq

def exit_sequence : Dialect → List ℤ
  | .MuseAtem => [kMuseEomId, kMuseStartId, kMuseAssistantId, kMuseSpaceToId,
                  kMuseEqUserId, kMuseMessageId]
  | .QwenThink => [kQwenThinkCloseId]
  | .InklingChannel => [kInkEndMessageId, kInkMessageModelId, kInkContentTextId]
  | .MistralThink => [kMistralThinkCloseId]

structure Channel where
  in_reasoning : Bool := false
  in_header : Bool := false
  hdr_prev : ℤ := -1
  hdr_cur : ℤ := -1

structure State where
  channel : Channel := {}
  t_think : ℕ := 0
  t_total : ℕ := 0
  steer_steps : ℕ := 0
  closed_cleanly : Bool := false

structure Config where
  mode : GateMode := .Think
  enabled : Bool := false
  active_alpha : ℚ := 0
  t_start : ℕ := 1024
  t_ramp : ℕ := 0

/-- On validated nonzero targets the baked factor is strictly positive.
Rational zero divided by any denominator is zero. -/
def effective_alpha (target_scale baked_scale : ℚ) (scale_explicit : Bool) : ℚ :=
  if scale_explicit then target_scale / baked_scale else 1

theorem omitted_scale (t b v : ℚ) :
    effective_alpha t b false * (b * v) = b * v := by simp_all [TundraAudit.ReasoningGate.effective_alpha]

lemma ratio_cancel (t b : ℚ) (hb : 0 < b) : t / b * b = t := by rw [_root_.div_mul_cancel₀]; positivity

lemma ratio_vector (t b v : ℚ) (hb : 0 < b) : t / b * (b * v) = t * v := by grind (splits := 4) (ematch := 3)

theorem explicit_scale (t b v : ℚ) (hb : 0 < b) :
    effective_alpha t b true * (b * v) = t * v := by apply TundraAudit.ReasoningGate.ratio_vector; assumption

theorem zero_target (b : ℚ) : effective_alpha 0 b true = 0 := by simp_all [TundraAudit.ReasoningGate.effective_alpha]

/-- An event contains the next registers, a counted body token flag and
a clean-close flag. In particular a message without a header is ignored. -/
structure Event where
  next : Channel
  count : Bool := false
  close : Bool := false

def muse (s : Channel) (tok : ℤ) : Event :=
  if tok == kMuseStartId then
    { next := { in_header := true }, close := s.in_reasoning }
  else if tok == kMuseMessageId then
    if s.in_header then
      { next := { s with in_header := false, in_reasoning :=
          (s.hdr_prev == kMuseSpaceToId || s.hdr_prev == kMuseToId) && s.hdr_cur == kMuseEqSelfId } }
    else { next := s }
  else if tok == kMuseEomId || tok == kMuseEotId then
    { next := { s with in_header := false, in_reasoning := false }, close := s.in_reasoning }
  else if s.in_header then
    { next := { s with hdr_prev := s.hdr_cur, hdr_cur := tok } }
  else { next := s, count := s.in_reasoning }

def delimited (op : ℤ) (closes : List ℤ) (s : Channel) (tok : ℤ) : Event :=
  if tok == op then { next := { s with in_reasoning := true } }
  else if closes.contains tok then
    { next := { s with in_reasoning := false }, close := s.in_reasoning }
  else { next := s, count := s.in_reasoning }

def transition : Dialect → Channel → ℤ → Event
  | .MuseAtem => muse
  | .QwenThink => delimited kQwenThinkOpenId [kQwenThinkCloseId]
  | .InklingChannel => delimited kInkContentThinkId [kInkEndMessageId, kInkContentTextId,
      kInkEndSamplingId, kInkContentToolJsonId, kInkContentToolTextId]
  | .MistralThink => delimited kMistralThinkOpenId [kMistralThinkCloseId]

def advance_dialect_only (d : Dialect) (s : Channel) (tok : ℤ) :=
  (transition d s tok).next

def advance_dialect_with_count (d : Dialect) (s : State) (tok : ℤ) : State :=
  let e := transition d s.channel tok
  { s with
    channel := e.next
    t_think := s.t_think + e.count.toNat
    t_total := s.t_total + 1
    closed_cleanly := s.closed_cleanly || e.close }

def serial (d : Dialect) (s : State) (ids : List ℤ) :=
  ids.foldl (advance_dialect_with_count d) s

def ingest_prompt (d : Dialect) (ids : List ℤ) : State :=
  { channel := ids.foldl (advance_dialect_only d) {} }

theorem ingest_prompt_zero_counters (d : Dialect) (ids : List ℤ) :
    (ingest_prompt d ids).channel = ids.foldl (advance_dialect_only d) {} ∧
    (ingest_prompt d ids).t_think = 0 ∧ (ingest_prompt d ids).t_total = 0 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · rfl

theorem step_projection (d : Dialect) (s : State) (tok : ℤ) :
    advance_dialect_only d s.channel tok = (advance_dialect_with_count d s tok).channel := by rfl

lemma channel_fold (d : Dialect) (ids : List ℤ) (s : State) :
    ids.foldl (advance_dialect_only d) (State.channel s) =
      State.channel (ids.foldl (advance_dialect_with_count d) s) := by aesop (add safe List.foldl_hom)

theorem prompt_matches_generated (d : Dialect) (ids : List ℤ) :
    (ingest_prompt d ids).channel = (serial d {} ids).channel := by
      have := @TundraAudit.ReasoningGate.channel_fold
      grind [TundraAudit.ReasoningGate.ingest_prompt, TundraAudit.ReasoningGate.serial]

def header_result (s : State) (ids : List ℤ) (self : Bool) : Prop :=
  (serial .MuseAtem s ids).channel.in_reasoning = self ∧
  (serial .MuseAtem s ids).channel.in_header = false ∧
  (serial .MuseAtem s ids).t_think = s.t_think

theorem muse_assistant_self (s : State) :
    header_result s [200022,140680,328,19669,200023] true := by
      unfold TundraAudit.ReasoningGate.header_result at *
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · rfl

theorem muse_short_self (s : State) :
    header_result s [200022,661,19669,200023] true := by
      unfold TundraAudit.ReasoningGate.header_result at *
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · rfl

theorem muse_final_user (s : State) :
    header_result s [200022,140680,328,76976,200023] false := by
      unfold TundraAudit.ReasoningGate.header_result at *
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · rfl

theorem muse_eom (s : State) : header_result s [200007] false := by
  unfold TundraAudit.ReasoningGate.header_result at *
  refine ⟨?_, ?_⟩
  · rfl
  · refine ⟨?_, ?_⟩
    · rfl
    · rfl
theorem muse_eot (s : State) : header_result s [200008] false := by
  unfold TundraAudit.ReasoningGate.header_result at *
  refine ⟨?_, ?_⟩
  · rfl
  · refine ⟨?_, ?_⟩
    · rfl
    · rfl

theorem muse_eom_clean (s : State) (h : s.channel.in_reasoning = true) :
    (advance_dialect_with_count .MuseAtem s 200007).closed_cleanly = true := by apply Bool.or_inr; assumption

theorem muse_eot_clean (s : State) (h : s.channel.in_reasoning = true) :
    (advance_dialect_with_count .MuseAtem s 200008).closed_cleanly = true := by apply Bool.or_inr; assumption

theorem exit_lengths :
    (exit_sequence .MuseAtem).length = 6 ∧ (exit_sequence .InklingChannel).length = 3 ∧
    (exit_sequence .QwenThink).length = 1 ∧ (exit_sequence .MistralThink).length = 1 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · rfl
          · rfl

theorem muse_exit_closes (s : State) :
    (serial .MuseAtem s (exit_sequence .MuseAtem)).channel.in_reasoning = false := by rfl

theorem ink_exit_closes (s : State) :
    (serial .InklingChannel s (exit_sequence .InklingChannel)).channel.in_reasoning = false := by rfl

theorem qwen_exit_closes (s : State) :
    (serial .QwenThink s (exit_sequence .QwenThink)).channel.in_reasoning = false := by rfl

theorem mistral_exit_closes (s : State) :
    (serial .MistralThink s (exit_sequence .MistralThink)).channel.in_reasoning = false := by rfl

section ExitProofs
attribute [local grind cases] Dialect
attribute [local aesop safe cases] Dialect
attribute [local simp] muse_exit_closes ink_exit_closes qwen_exit_closes mistral_exit_closes
attribute [local grind =] muse_exit_closes ink_exit_closes qwen_exit_closes mistral_exit_closes

theorem exit_closes (d : Dialect) (s : State) :
    (serial d s (exit_sequence d)).channel.in_reasoning = false := by aesop (add safe TundraAudit.ReasoningGate.Dialect.rec)

end ExitProofs

/-- Saturating linear ramp `min 1 (dt / width)`. For `width = 0` it is `0` by Mathlib's convention. -/
def linearRamp (dt width : ℕ) : ℚ := min 1 ((dt : ℚ) / width)

def ramp (t start width : ℕ) : ℚ :=
  if width = 0 then (if start ≤ t then 1 else 0) else linearRamp (t - start) width

def ramp_factor (c : Config) (s : State) : ℚ :=
  if c.mode = .Always then 1 else
  if s.channel.in_reasoning then ramp s.t_think c.t_start c.t_ramp else 0

def live (c : Config) : Bool := c.enabled && decide (c.active_alpha ≠ 0)

def should_steer (c : Config) (s : State) (is_prefill : Bool) : Bool :=
  live c && (decide (c.mode = .Always) || (!is_prefill && decide (0 < ramp_factor c s)))

def current_scale (c : Config) (s : State) (is_prefill : Bool) : ℚ :=
  if should_steer c s is_prefill then c.active_alpha * ramp_factor c s else 0

section RampProofs
lemma fraction_nonneg (dt r : ℕ) : 0 ≤ (dt : ℚ) / r := by grind [Nat.cast_zero, Rat.div_nonneg, Nat.cast_one, Int.ediv_nonneg, Int.ediv_nonneg_of_nonneg_of_nonneg, _root_.div_eq_mul_inv, Int.ediv_nonneg_of_nonpos_of_nonpos, _root_.mul_nonneg, Mathlib.Meta.Positivity.int_div_nonneg_of_pos_of_nonneg, Nat.cast_nonneg, Mathlib.Meta.Positivity.int_div_nonneg_of_pos_of_pos, Int.cast_natCast, Mathlib.Meta.Positivity.int_div_nonneg_of_nonneg_of_pos, _root_.div_nonneg, Nat.cast_nonneg', Int.self_le_ediv_of_nonpos_of_nonneg]

attribute [local grind! .] fraction_nonneg

lemma linear_nonneg (dt r : ℕ) : 0 ≤ min 1 ((dt : ℚ) / r) := by grind

lemma linear_bounds (dt r : ℕ) : 0 ≤ linearRamp dt r ∧ linearRamp dt r ≤ 1 := by
  refine ⟨?_, ?_⟩
  · apply TundraAudit.ReasoningGate.linear_nonneg
  · apply _root_.min_le_left

lemma linear_mono (a b r : ℕ) (h : a ≤ b) : linearRamp a r ≤ linearRamp b r := by
  apply _root_.min_le_min_left
  aesop (add safe _root_.div_le_div_of_nonneg_right)

lemma linear_exact (dt r : ℕ) (h : dt ≤ r) : linearRamp dt r = (dt : ℚ) / r := by
  apply _root_.min_eq_right
  aesop (add safe _root_.div_le_one_of_le₀)

lemma ratio_at_least_one (x y : ℚ) (hy : 0 < y) (h : y ≤ x) : 1 ≤ x / y := by rw [le_div_iff₀ (by positivity)]; linarith

lemma fraction_sat (dt r : ℕ) (hr : 0 < r) (h : r ≤ dt) : 1 ≤ (dt : ℚ) / r := by aesop (add safe TundraAudit.ReasoningGate.ratio_at_least_one)

lemma linear_sat (dt r : ℕ) (hr : 0 < r) (h : r ≤ dt) : linearRamp dt r = 1 := by
  apply _root_.min_eq_left
  apply TundraAudit.ReasoningGate.fraction_sat <;> assumption

theorem ramp_step (t a : ℕ) : ramp t a 0 = if a ≤ t then 1 else 0 := by rfl

lemma linear_elapsed (t a r : ℕ) (h : t ≤ a + r) :
    linearRamp (t - a) r = ((t - a : ℕ) : ℚ) / r := by exact TundraAudit.ReasoningGate.linear_exact (t - a) r (tsub_le_iff_right.mpr (tsub_le_iff_right.mp (tsub_le_iff_left.mpr h)))

lemma ramp_positive_width (t a r : ℕ) (hr : 0 < r) :
    ramp t a r = linearRamp (t - a) r := by
      fun_induction Nat.sub t a <;> simp_all [TundraAudit.ReasoningGate.ramp, TundraAudit.ReasoningGate.linearRamp]
      · rename_i x
        intro h
        subst h
        contradiction
      · rename_i x b h
        intro h1
        subst h1
        contradiction

attribute [local simp] ramp_positive_width linear_elapsed

theorem ramp_interpolation (t a r : ℕ) (hr : 0 < r) (_ha : a ≤ t) (ht : t ≤ a + r) :
    ramp t a r = ((t - a : ℕ) : ℚ) / r := by aesop (add safe TundraAudit.ReasoningGate.ramp_positive_width)

lemma elapsed_sat (t a r : ℕ) (hr : 0 < r) (h : a + r ≤ t) : linearRamp (t - a) r = 1 := by
  apply TundraAudit.ReasoningGate.linear_sat
  · aesop (add safe TundraAudit.ReasoningGate.linear_sat)
  · omega

attribute [local grind =] elapsed_sat

lemma saturated_pos (t a r : ℕ) (h : a + r ≤ t) (hr : 0 < r) : ramp t a r = 1 := by aesop (add safe TundraAudit.ReasoningGate.elapsed_sat)

lemma saturated_zero (t a : ℕ) (h : a ≤ t) : ramp t a 0 = 1 := by
  rw [TundraAudit.ReasoningGate.ramp_step]
  aesop (add safe TundraAudit.ReasoningGate.ramp_step)

section Saturation
attribute [local simp] saturated_pos saturated_zero elapsed_sat
attribute [local aesop safe apply] elapsed_sat
attribute [local grind =] saturated_pos saturated_zero
attribute [local aesop unsafe apply] saturated_pos saturated_zero

lemma width_cases (r : ℕ) : r = 0 ∨ 0 < r := by apply Nat.eq_zero_or_pos

lemma saturated_cases (t a r : ℕ) (h : a + r ≤ t) (hw : r = 0 ∨ 0 < r) : ramp t a r = 1 := by aesop (add safe TundraAudit.ReasoningGate.saturated_zero)

theorem ramp_saturated (t a r : ℕ) (h : a + r ≤ t) : ramp t a r = 1 := by exact TundraAudit.ReasoningGate.saturated_cases t a r h (TundraAudit.ReasoningGate.width_cases r)

end Saturation

lemma elapsed_mono (t u a r : ℕ) (h : t ≤ u) :
    linearRamp (t - a) r ≤ linearRamp (u - a) r := by exact TundraAudit.ReasoningGate.linear_mono (t - a) (u - a) r (Nat.sub_le_sub_right h a)

lemma choose_mono (x y : ℚ) (t u a r : ℕ) (ht : t ≤ u) (h : x ≤ y) :
    (if r = 0 then (if a ≤ t then (1 : ℚ) else 0) else x) ≤
    (if r = 0 then (if a ≤ u then (1 : ℚ) else 0) else y) := by grind

lemma compare_ramps (t u a r : ℕ) (h : t ≤ u)
    (hx : linearRamp (t - a) r ≤ linearRamp (u - a) r) :
    ramp t a r ≤ ramp u a r := by apply TundraAudit.ReasoningGate.choose_mono <;> assumption

attribute [local aesop safe apply] compare_ramps elapsed_mono

theorem ramp_monotone (t u a r : ℕ) (h : t ≤ u) : ramp t a r ≤ ramp u a r := by aesop (add safe TundraAudit.ReasoningGate.compare_ramps)

lemma choose_bounds (x : ℚ) (t a r : ℕ) (h : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ (if r = 0 then (if a ≤ t then (1 : ℚ) else 0) else x) ∧
    (if r = 0 then (if a ≤ t then (1 : ℚ) else 0) else x) ≤ 1 := by
      refine ⟨?_, ?_⟩
      · obtain ⟨ha, hb⟩ := h
        grind
      · obtain ⟨ha, hb⟩ := h
        grind

lemma mode_bounds (x : ℚ) (mode : GateMode) (inside : Bool) (h : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ (if mode = .Always then 1 else if inside then x else 0) ∧
    (if mode = .Always then 1 else if inside then x else 0) ≤ 1 := by
      refine ⟨?_, ?_⟩
      · obtain ⟨ha, hb⟩ := h
        grind
      · obtain ⟨ha, hb⟩ := h
        grind

theorem ramp_factor_bounds (c : Config) (s : State) :
    0 ≤ ramp_factor c s ∧ ramp_factor c s ≤ 1 := by
      refine ⟨?_, ?_⟩
      · (cases c; cases s; simp only [TundraAudit.ReasoningGate.ramp_factor, TundraAudit.ReasoningGate.ramp, TundraAudit.ReasoningGate.linearRamp] at *; first | rfl | grind)
      · (cases c; cases s; simp only [TundraAudit.ReasoningGate.ramp_factor, TundraAudit.ReasoningGate.ramp, TundraAudit.ReasoningGate.linearRamp] at *; first | rfl | grind)

lemma mode_mono (x y : ℚ) (mode : GateMode) (a b : Bool)
    (ha : a = true) (hb : b = true) (h : x ≤ y) :
    (if mode = .Always then 1 else if a then x else 0) ≤
    (if mode = .Always then 1 else if b then y else 0) := by grind

lemma compare_modes (c : Config) (s u : State)
    (hs : s.channel.in_reasoning = true) (hu : u.channel.in_reasoning = true)
    (hx : ramp s.t_think c.t_start c.t_ramp ≤ ramp u.t_think c.t_start c.t_ramp) :
    ramp_factor c s ≤ ramp_factor c u := by apply TundraAudit.ReasoningGate.mode_mono <;> assumption

attribute [local aesop safe apply] compare_modes ramp_monotone

theorem ramp_factor_mono (c : Config) (s u : State)
    (hs : s.channel.in_reasoning = true) (hu : u.channel.in_reasoning = true)
    (h : s.t_think ≤ u.t_think) : ramp_factor c s ≤ ramp_factor c u := by aesop (add safe TundraAudit.ReasoningGate.compare_modes)

lemma linear_zero (r : ℕ) : linearRamp 0 r = 0 := by rw [TundraAudit.ReasoningGate.linear_exact] <;> first | linarith | norm_num

attribute [local grind =] linear_zero

lemma elapsed_zero (t a r : ℕ) (h : t ≤ a) : linearRamp (t - a) r = 0 := by aesop (add safe TundraAudit.ReasoningGate.linear_zero)

attribute [local grind =] elapsed_zero

lemma early_zero (t a : ℕ) (h : t < a) : ramp t a 0 = 0 := by
  rw [TundraAudit.ReasoningGate.ramp_step]
  aesop (add safe TundraAudit.ReasoningGate.ramp_step)

attribute [local simp] elapsed_zero linear_zero
attribute [local aesop safe apply] elapsed_zero

lemma early_pos (t a r : ℕ) (h : t ≤ a) (hr : 0 < r) : ramp t a r = 0 := by aesop (add safe TundraAudit.ReasoningGate.elapsed_zero)

attribute [local simp] early_zero early_pos
attribute [local grind =] early_zero early_pos
attribute [local aesop unsafe apply] early_zero early_pos
lemma early_partition (t a r : ℕ) (h : t < a ∨ (0 < r ∧ t ≤ a)) :
    (r = 0 ∧ t < a) ∨ (0 < r ∧ t ≤ a) := by omega

lemma early_cases (t a r : ℕ) (h : (r = 0 ∧ t < a) ∨ (0 < r ∧ t ≤ a)) :
    ramp t a r = 0 := by aesop (add safe TundraAudit.ReasoningGate.early_zero)

lemma ramp_early (t a r : ℕ) (h : t < a ∨ (0 < r ∧ t ≤ a)) : ramp t a r = 0 := by exact TundraAudit.ReasoningGate.early_cases t a r (TundraAudit.ReasoningGate.early_partition t a r h)

lemma scale_zero_ramp (c : Config) (s : State) (p : Bool) (h : ramp_factor c s = 0) :
    current_scale c s p = 0 := by
      cases c
      cases s
      simp only [TundraAudit.ReasoningGate.current_scale] at *
      grind

theorem think_prefill (c : Config) (s : State) (h : c.mode = .Think) :
    current_scale c s true = 0 := by
      cases c
      cases s
      simp only [TundraAudit.ReasoningGate.current_scale, TundraAudit.ReasoningGate.should_steer, TundraAudit.ReasoningGate.ramp_factor, TundraAudit.ReasoningGate.live, TundraAudit.ReasoningGate.ramp, TundraAudit.ReasoningGate.linearRamp] at *
      first | rfl | grind

theorem outside_think (c : Config) (s : State) (p : Bool)
    (hm : c.mode = .Think) (h : s.channel.in_reasoning = false) :
    current_scale c s p = 0 := by
      apply TundraAudit.ReasoningGate.scale_zero_ramp
      have h_inst := TundraAudit.ReasoningGate.think_prefill c s hm
      cases c
      cases s
      simp only [TundraAudit.ReasoningGate.ramp_factor] at *
      grind

attribute [local grind =] ramp_early scale_zero_ramp ramp_factor
lemma think_zero (c : Config) (s : State) (hm : c.mode = .Think)
    (hz : ramp s.t_think c.t_start c.t_ramp = 0) : ramp_factor c s = 0 := by
      have h_inst := TundraAudit.ReasoningGate.think_prefill c s hm
      cases c
      cases s
      simp only [TundraAudit.ReasoningGate.ramp_factor] at *
      grind

section EarlyScale
attribute [local aesop safe apply] think_zero ramp_early scale_zero_ramp

lemma early_scale (c : Config) (s : State) (p : Bool) (hm : c.mode = .Think)
    (h : s.t_think < c.t_start ∨ (0 < c.t_ramp ∧ s.t_think ≤ c.t_start)) :
    current_scale c s p = 0 := by aesop (add safe TundraAudit.ReasoningGate.ramp_early)

end EarlyScale
attribute [local simp] early_scale think_prefill outside_think
attribute [local grind =] early_scale think_prefill outside_think
attribute [local aesop unsafe apply] early_scale outside_think think_prefill

theorem short_think_zero_scale (c : Config) (s : State) (p : Bool) (hm : c.mode = .Think)
    (h : s.channel.in_reasoning = false ∨ p = true ∨ s.t_think < c.t_start ∨
      (0 < c.t_ramp ∧ s.t_think ≤ c.t_start)) :
    current_scale c s p = 0 := by aesop (add safe TundraAudit.ReasoningGate.think_prefill)

end RampProofs

/-- One decode forward, followed by one generated token. Verification
advances only the token state and does not charge speculative forwards. -/
def decode (c : Config) (d : Dialect) (s : State) (tok : ℤ) : State :=
  { advance_dialect_with_count d s tok with
    steer_steps := s.steer_steps + (should_steer c s false).toNat }

def bounded (s : State) := s.t_think ≤ s.t_total ∧ s.steer_steps ≤ s.t_total

lemma bool_inc (b : Bool) : b.toNat ≤ 1 := by exact Bool.toNat_le b

lemma inc_le (n m : ℕ) (b : Bool) (h : n ≤ m) : n + b.toNat ≤ m + 1 := by linarith [TundraAudit.ReasoningGate.bool_inc b]

lemma counts_bounded (a b n : ℕ) (x y : Bool) (h : a ≤ n ∧ b ≤ n) :
    a + x.toNat ≤ n + 1 ∧ b + y.toNat ≤ n + 1 := by
      refine ⟨?_, ?_⟩
      · obtain ⟨ha, hb⟩ := h
        apply TundraAudit.ReasoningGate.inc_le; assumption
      · obtain ⟨ha, hb⟩ := h
        apply TundraAudit.ReasoningGate.inc_le; assumption

lemma decode_bounded (c : Config) (d : Dialect) (s : State) (tok : ℤ) (h : bounded s) :
    bounded (decode c d s tok) := by apply TundraAudit.ReasoningGate.counts_bounded; assumption

attribute [local simp] decode_bounded

theorem generated_invariants (c : Config) (d : Dialect) (s : State) (ids : List ℤ)
    (h : bounded s) : bounded (ids.foldl (decode c d) s) := by aesop (add safe List.foldlRecOn)

/-- The anchor was already committed. The scan starts with row zero. -/
def fill_verify_scales (c : Config) (d : Dialect) (s : State) (toks : List ℤ) :=
  ((toks.tail.scanl (advance_dialect_with_count d) s).take toks.length).map (fun q => current_scale c q false)

theorem chain_verify_scale_eq_serial (c : Config) (d : Dialect) (s : State)
    (toks : List ℤ) (r : ℕ) (hr : r < (fill_verify_scales c d s toks).length) :
    (fill_verify_scales c d s toks)[r] = current_scale c (serial d s (toks.tail.take r)) false := by
      cases c
      cases s
      simp only [TundraAudit.ReasoningGate.fill_verify_scales, TundraAudit.ReasoningGate.current_scale, TundraAudit.ReasoningGate.serial, TundraAudit.ReasoningGate.should_steer, TundraAudit.ReasoningGate.ramp_factor, TundraAudit.ReasoningGate.ramp] at *
      grind

/-- parent n is the parent of row n+1. Fin encodes both bounds. A finite
plan can be extended arbitrarily beyond min(count, MAX_TREE_N), since no
earlier row can read the extension. -/
structure TreePlan where
  parent : (n : ℕ) → Fin (n+1)
  ids : ℕ → ℤ

/-- Functional form of the shared state table, one read per nonroot row. -/
def treeRows (p : TreePlan) (s : State) : ℕ → State
  | 0 => s
  | n+1 => advance_dialect_with_count .MuseAtem (treeRows p s (p.parent n).val) (p.ids (n+1))
termination_by r => r

/-- The unique path from the root, omitting its already-consumed id. -/
def pathTokens (p : TreePlan) : ℕ → List ℤ
  | 0 => []
  | n+1 => pathTokens p (p.parent n).val ++ [p.ids (n+1)]
termination_by r => r

def fill_glimmer_tree_row_scales (c : Config) (p : TreePlan) (s : State) (r : ℕ) :=
  current_scale c (treeRows p s r) false

lemma serial_snoc (d : Dialect) (s : State) (xs : List ℤ) (x : ℤ) :
    serial d s (xs ++ [x]) = advance_dialect_with_count d (serial d s xs) x := by exact List.foldl_append

attribute [local simp] treeRows pathTokens serial_snoc

theorem tree_state_eq_serial (p : TreePlan) (s : State) (r : ℕ) :
    treeRows p s r = serial .MuseAtem s (pathTokens p r) := by fun_induction TundraAudit.ReasoningGate.treeRows p s r <;> simp_all [TundraAudit.ReasoningGate.serial]

attribute [local simp] tree_state_eq_serial fill_glimmer_tree_row_scales

theorem tree_verify_scale_eq_serial_along_path (c : Config) (p : TreePlan) (s : State) (r : ℕ) :
    fill_glimmer_tree_row_scales c p s r =
      current_scale c (serial .MuseAtem s (pathTokens p r)) false := by simp

theorem path_extension (p : TreePlan) (n prev : ℕ) (h : (p.parent n).val = prev) :
    pathTokens p (n+1) = pathTokens p prev ++ [p.ids (n+1)] := by
      subst h
      apply TundraAudit.ReasoningGate.pathTokens.eq_2

/- Deadline arithmetic is signed so an overspent budget stays negative.
The pending suffix represents forced_cursor_ on an already armed exit.
An empty some indicates the extra poll that clears forced_active_. -/
structure Deadline where
  deadline_remaining : ℤ
  max_new_tokens : ℤ
  deadline_forced : Bool := false
  pending : Option (List ℤ) := none

def trigger (limit len : ℤ) := max limit len

def eligible (c : Config) (s : State) (b : Deadline) (len : ℤ) : Bool :=
  live c && !b.deadline_forced && s.channel.in_reasoning &&
    decide (0 < b.deadline_remaining ∧ 0 < b.max_new_tokens ∧ 0 < len)

def in_window (remaining limit len : ℤ) : Bool :=
  decide (len ≤ remaining ∧ remaining ≤ trigger limit len)

def just_triggered (c : Config) (s : State) (b : Deadline) (len : ℤ) : Bool :=
  b.pending.isNone && eligible c s b len &&
    in_window (b.max_new_tokens - s.t_total) b.deadline_remaining len

def poll_deadline_token (c : Config) (s : State) (b : Deadline) (xs : List ℤ) :
    Option ℤ × Deadline :=
  match b.pending with
  | some [] => (none, { b with pending := none })
  | some (t :: ts) => (some t, { b with pending := some ts })
  | none =>
    if just_triggered c s b xs.length then
      (xs.head?, { b with deadline_forced := true, pending := some xs.tail })
    else (none, b)

def normal_budget (ok : Bool) (remaining limit len : ℤ) : ℤ :=
  if ok && decide (len ≤ remaining) then max 0 (remaining - trigger limit len) else -1

def max_tokens_before_deadline (c : Config) (s : State) (b : Deadline) (len : ℤ) : ℤ :=
  if b.pending.getD [] != [] then 0
  else normal_budget (eligible c s b len) (b.max_new_tokens - s.t_total) b.deadline_remaining len

def near_deadline (rem window : ℤ) : Bool := decide (0 ≤ rem ∧ rem ≤ max window 1)

/-- The active hash is opaque. Only its zero remapping matters to the gate. -/
def cache_key (c : Config) (digest hash : ℕ) :=
  if live c && digest != 0 then (if hash = 0 then 1 else hash) else 0

lemma live_off (c : Config) (h : c.active_alpha = 0 ∨ c.enabled = false) : live c = false := by
  cases c
  simp only [TundraAudit.ReasoningGate.live] at *
  grind

lemma steer_off (c : Config) (s : State) (p : Bool) (h : live c = false) :
    should_steer c s p = false := by
      cases c
      cases s
      simp only [TundraAudit.ReasoningGate.should_steer] at *
      grind

lemma scale_off (c : Config) (s : State) (p : Bool) (h : live c = false) :
    current_scale c s p = 0 := by
      cases c
      cases s
      simp only [TundraAudit.ReasoningGate.current_scale, TundraAudit.ReasoningGate.should_steer] at *
      grind

lemma trigger_off (c : Config) (s : State) (b : Deadline) (len : ℤ) (h : live c = false) :
    just_triggered c s b len = false := by
      cases c
      cases s
      cases b
      simp only [TundraAudit.ReasoningGate.just_triggered, TundraAudit.ReasoningGate.live, TundraAudit.ReasoningGate.eligible, TundraAudit.ReasoningGate.in_window, TundraAudit.ReasoningGate.trigger] at *
      first | rfl | grind

lemma poll_off (c : Config) (s : State) (b : Deadline) (xs : List ℤ)
    (h : live c = false) (hp : b.pending = none) :
    poll_deadline_token c s b xs = (none, b) := by
      cases c
      cases s
      cases b
      simp only [TundraAudit.ReasoningGate.poll_deadline_token, TundraAudit.ReasoningGate.live, TundraAudit.ReasoningGate.just_triggered, TundraAudit.ReasoningGate.eligible, TundraAudit.ReasoningGate.in_window, TundraAudit.ReasoningGate.trigger] at *
      first | rfl | grind

lemma budget_off (c : Config) (s : State) (b : Deadline) (len : ℤ)
    (h : live c = false) (hp : b.pending = none) :
    max_tokens_before_deadline c s b len = -1 := by
      cases c
      cases s
      cases b
      simp only [TundraAudit.ReasoningGate.max_tokens_before_deadline, TundraAudit.ReasoningGate.live, TundraAudit.ReasoningGate.normal_budget, TundraAudit.ReasoningGate.eligible, TundraAudit.ReasoningGate.trigger] at *
      first | rfl | grind

lemma key_off (c : Config) (digest hash : ℕ) (h : live c = false) :
    cache_key c digest hash = 0 := by
      cases c
      simp only [TundraAudit.ReasoningGate.cache_key] at *
      grind

attribute [local grind =] live_off steer_off scale_off poll_off budget_off key_off

theorem total_zero_scale_unloaded_parity (c : Config) (s : State) (p : Bool)
    (b : Deadline) (xs : List ℤ) (digest hash : ℕ)
    (h : c.active_alpha = 0 ∨ c.enabled = false) (hp : b.pending = none) :
    should_steer c s p = false ∧ current_scale c s p = 0 ∧
    poll_deadline_token c s b xs = (none, b) ∧
    max_tokens_before_deadline c s b xs.length = -1 ∧ cache_key c digest hash = 0 := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.ReasoningGate.steer_off
        exact TundraAudit.ReasoningGate.live_off ‹_› ‹_›
      · refine ⟨?_, ?_⟩
        · apply TundraAudit.ReasoningGate.scale_off
          exact TundraAudit.ReasoningGate.live_off ‹_› ‹_›
        · refine ⟨?_, ?_⟩
          · refine Prod.ext ?_ ?_ <;> grind
          · refine ⟨?_, ?_⟩
            · exact TundraAudit.ReasoningGate.budget_off c s b ↑xs.length (TundraAudit.ReasoningGate.live_off c h) hp
            · exact TundraAudit.ReasoningGate.key_off c digest hash (TundraAudit.ReasoningGate.live_off c h)

theorem deadline_never_truncates_exit (c : Config) (s : State) (b : Deadline) (len : ℤ)
    (h : just_triggered c s b len = true) :
    len ≤ b.max_new_tokens - s.t_total ∧
    b.max_new_tokens - s.t_total ≤ trigger b.deadline_remaining len := by
      refine ⟨?_, ?_⟩
      · (cases c; cases s; cases b; simp only [TundraAudit.ReasoningGate.just_triggered, TundraAudit.ReasoningGate.eligible, TundraAudit.ReasoningGate.in_window, TundraAudit.ReasoningGate.live, TundraAudit.ReasoningGate.trigger] at *; first | rfl | grind)
      · (cases c; cases s; cases b; simp only [TundraAudit.ReasoningGate.trigger, TundraAudit.ReasoningGate.just_triggered, TundraAudit.ReasoningGate.eligible, TundraAudit.ReasoningGate.in_window, TundraAudit.ReasoningGate.live] at *; first | rfl | grind)

theorem poll_arms_exit (c : Config) (s : State) (b : Deadline) (x : ℤ) (xs : List ℤ)
    (hp : b.pending = none) (h : just_triggered c s b (x :: xs).length = true) :
    poll_deadline_token c s b (x :: xs) =
      (some x, { b with deadline_forced := true, pending := some xs }) := by
        cases c
        cases s
        cases b
        simp only [TundraAudit.ReasoningGate.poll_deadline_token, TundraAudit.ReasoningGate.just_triggered] at *
        grind

theorem poll_drains_exit (c : Config) (s : State) (b : Deadline) (x : ℤ) (xs seq : List ℤ)
    (hp : b.pending = some (x :: xs)) :
    poll_deadline_token c s b seq = (some x, { b with pending := some xs }) := by
      cases c
      cases s
      cases b
      simp only [TundraAudit.ReasoningGate.poll_deadline_token] at *
      grind

attribute [local simp] eligible just_triggered
theorem deadline_at_most_once (c : Config) (s : State) (b : Deadline) (len : ℤ)
    (h : b.deadline_forced = true) : just_triggered c s b len = false := by
      cases c
      cases s
      cases b
      simp only [TundraAudit.ReasoningGate.just_triggered, TundraAudit.ReasoningGate.eligible, TundraAudit.ReasoningGate.in_window, TundraAudit.ReasoningGate.live, TundraAudit.ReasoningGate.trigger] at *
      first | rfl | grind

theorem not_near_deadline_safe_window (ok : Bool) (remaining limit len window k : ℤ)
    (h : max window 1 < normal_budget ok remaining limit len)
    (hk : 1 ≤ k) (hw : k ≤ window) :
    trigger limit len ≤ remaining - k ∧ len ≤ trigger limit len := by
      refine ⟨?_, ?_⟩
      · cases ok <;> first | rfl | decide | (norm_num [TundraAudit.ReasoningGate.trigger, TundraAudit.ReasoningGate.normal_budget] at *; done) | (simp_all [TundraAudit.ReasoningGate.trigger, TundraAudit.ReasoningGate.normal_budget]; done) | grind [TundraAudit.ReasoningGate.trigger, TundraAudit.ReasoningGate.normal_budget]
      · cases ok <;> first | rfl | decide | (norm_num [TundraAudit.ReasoningGate.trigger, TundraAudit.ReasoningGate.normal_budget] at *)

attribute [local grind =] normal_budget max_tokens_before_deadline trigger

theorem speculative_batch_safe (c : Config) (s : State) (b : Deadline) (len window k : ℤ)
    (h : max window 1 < max_tokens_before_deadline c s b len)
    (hk : 1 ≤ k) (hw : k ≤ window) :
    trigger b.deadline_remaining len ≤ b.max_new_tokens - s.t_total - k ∧
    len ≤ trigger b.deadline_remaining len := by
      refine ⟨?_, ?_⟩
      · grind
      · grind

theorem guard_clear (rem window : ℤ) (h : max window 1 < rem) :
    near_deadline rem window = false := by simp_all [TundraAudit.ReasoningGate.near_deadline]

/-- The arithmetic window uses the number of committed tokens, independent
of their dialect, contents, or the number of speculative proposals. -/
lemma total_step (d : Dialect) (s : State) (t : ℤ) :
    (advance_dialect_with_count d s t).t_total = s.t_total + 1 := by rfl

attribute [local simp] total_step

theorem serial_total (d : Dialect) (s : State) (ids : List ℤ) :
    (ids.foldl (advance_dialect_with_count d) s).t_total = s.t_total + ids.length := by
      fun_induction List.length ids generalizing s <;> simp_all [TundraAudit.ReasoningGate.advance_dialect_with_count]
      rename_i head tail h
      linarith [TundraAudit.ReasoningGate.total_step d s head]

theorem forced_exit_complete (d : Dialect) (s : State) :
    (serial d s (exit_sequence d)).channel.in_reasoning = false ∧
    (serial d s (exit_sequence d)).t_total = s.t_total + (exit_sequence d).length := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.ReasoningGate.exit_closes
      · apply TundraAudit.ReasoningGate.serial_total

end TundraAudit.ReasoningGate
