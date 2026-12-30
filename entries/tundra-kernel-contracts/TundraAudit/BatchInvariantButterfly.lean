-- SPDX-License-Identifier: MIT
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

namespace TundraAudit.Butterfly

variable {α : Type} (op : α → α → α)

def butterflyPair (b : Bool) (x y : α) := if b then op y x else op x y

theorem pair_comm (hcomm : ∀ x y, op x y = op y x) (b : Bool) (x y : α) :
    butterflyPair op b x y = op x y := by simp_all [TundraAudit.Butterfly.butterflyPair]

def stride (L : ℕ) := 2 ^ (5 - L)
@[local simp] def tsum_lane (L k : ℕ) := k * stride L
@[local simp] def tsum_token (L lane : ℕ) := lane / stride L

@[local grind .] theorem stride_pos (L : ℕ) : 0 < stride L := by apply Nat.two_pow_pos

@[local grind =] theorem tsum_token_lane_id (L k : ℕ) : tsum_token L (tsum_lane L k) = k := by
  apply Nat.mul_div_cancel
  apply TundraAudit.Butterfly.stride_pos

theorem tsum_lane_injective (L i j : ℕ) (h : tsum_lane L i = tsum_lane L j) : i = j := by
  have := @TundraAudit.Butterfly.tsum_token_lane_id
  have := @TundraAudit.Butterfly.stride_pos
  aesop (add safe Nat.eq_of_mul_eq_mul_right)

@[local grind =] lemma warp_partition (L : ℕ) (h : L ≤ 5) : 2^L * stride L = 32 := by
  have := @Nat.pow_add
  have := @Nat.add_sub_of_le
  interval_cases L <;> first | omega | (norm_num at *; done) | decide

lemma owner_bound (L k : ℕ) (hk : k < 2^L) : tsum_lane L k < 2^L * stride L := by
  apply Nat.mul_lt_mul_of_pos_right
  · linarith [TundraAudit.Butterfly.stride_pos k]
  · apply TundraAudit.Butterfly.stride_pos

@[local grind .] theorem tsum_lane_lt_32 (L k : ℕ) (h : L ≤ 5) (hk : k < 2^L) :
    tsum_lane L k < 32 := by linarith [TundraAudit.Butterfly.owner_bound L k hk, TundraAudit.Butterfly.warp_partition L h]

@[local simp] def fiber (L k : ℕ) := Finset.Ico (tsum_lane L k) (tsum_lane L (k+1))

lemma fiber_token (L k i : ℕ) (hi : i ∈ fiber L k) : tsum_token L i = k := by aesop (add safe Nat.div_eq_of_lt_le)

lemma owner_upper (L i : ℕ) : i < i / stride L * stride L + stride L := by simp only [Nat.lt_div_mul_add, TundraAudit.Butterfly.stride_pos]

lemma owner_lower (L i : ℕ) : i / stride L * stride L ≤ i := by apply Nat.div_mul_le_self

lemma fiber_limits (L i : ℕ) : tsum_lane L (tsum_token L i) ≤ i ∧
    i < tsum_lane L (tsum_token L i + 1) := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.Butterfly.owner_lower
      · have := @TundraAudit.Butterfly.owner_lower
        have := @TundraAudit.Butterfly.owner_upper
        have := @Nat.succ_mul
        aesop (add safe TundraAudit.Butterfly.owner_lower)

lemma inside_fiber (L k i : ℕ) (h : tsum_lane L k ≤ i ∧ i < tsum_lane L (k+1)) :
    i ∈ fiber L k := by
  exact Finset.mem_Ico.mpr h

lemma token_fiber (L i : ℕ) : i ∈ fiber L (tsum_token L i) := by exact TundraAudit.Butterfly.inside_fiber L (TundraAudit.Butterfly.tsum_token L i) i (TundraAudit.Butterfly.fiber_limits L i)

@[local grind =] lemma fiber_size (L k : ℕ) : (fiber L k).card = stride L := by simp [Nat.succ_mul]

@[local grind =] lemma stride_div (L : ℕ) (h : L ≤ 5) : stride L = 32 / 2^L := by
  have h_inst := TundraAudit.Butterfly.warp_partition L h
  (
    have := @Nat.pow_add
    have := @Nat.add_sub_of_le
    interval_cases L <;> omega

  )

theorem fiber_cardinality (L k : ℕ) (h : L ≤ 5) : (fiber L k).card = 32 / 2^L := by
  rw [← TundraAudit.Butterfly.stride_div]
  · apply TundraAudit.Butterfly.fiber_size
  · linarith [TundraAudit.Butterfly.stride_div L h, TundraAudit.Butterfly.fiber_size k k]

/-! A backward slice of the shuffle network. At offset O the two source
lanes have identical low bits (base) and opposite O bits. Higher bits
were already reduced. The output lane determines the operand order. -/
def high (lane O : ℕ) := decide (lane / O % 2 = 1)
def stage (b : Bool) (O : ℕ) (f : ℕ → α) (base : ℕ) :=
  butterflyPair op b (f base) (f (base + O))

@[local grind =] lemma stage_comm (hcomm : ∀ x y, op x y = op y x) (b : Bool) (O : ℕ) (f : ℕ → α) :
    stage op b O f = stage op false O f := by
      apply _root_.funext
      intro x
      apply TundraAudit.Butterfly.pair_comm; assumption

lemma stage_canonical (hcomm : ∀ x y, op x y = op y x) (b : Bool) (O : ℕ) (f : ℕ → α) :
    stage op b O f = fun i => op (f i) (f (i+O)) := by
      apply _root_.funext
      intro x
      apply TundraAudit.Butterfly.pair_comm; assumption

@[local simp] def tplain (f : ℕ → α) (lane : ℕ) :=
  stage op (high lane 1) 1 (stage op (high lane 2) 2 (stage op (high lane 4) 4
    (stage op (high lane 8) 8 (stage op (high lane 16) 16 f)))) 0

def Comm (f : α → α → α) := ∀ x y, f x y = f y x

@[local grind =] lemma stage_fixed (hc : Comm op) (b : Bool) (O : ℕ) (f : ℕ → α) :
    stage op b O f = stage op false O f := by
      have hc_1 := by unfold TundraAudit.Butterfly.Comm at hc; exact hc
      apply TundraAudit.Butterfly.stage_comm; assumption

@[local simp] lemma stage_partial (hc : Comm op) (b : Bool) (O : ℕ) :
    stage op b O = stage op false O := by
      have hc_1 := by unfold TundraAudit.Butterfly.Comm at hc; exact hc
      apply _root_.funext
      intro x
      apply TundraAudit.Butterfly.stage_fixed; assumption

@[local simp, local grind =] lemma stage_map (hc : Comm op) (b : Bool) :
    stage op b = stage op false := by
      funext x x1 x2
      simp [hc]

attribute [local simp] stage_fixed

lemma constant_network (he : ∀ b, stage op b = stage op false) (f : ℕ → α) (i j : ℕ) :
    tplain op f i = tplain op f j := by norm_num [*]

lemma all_lanes (hc : Comm op) (f : ℕ → α) (i j : ℕ) :
    tplain op f i = tplain op f j := by aesop (add safe TundraAudit.Butterfly.constant_network)

theorem tplain_lane_invariant (hcomm : ∀ x y, op x y = op y x) (f : ℕ → α) (i j : ℕ) :
    tplain op f i = tplain op f j := by apply TundraAudit.Butterfly.all_lanes; assumption

/- Each half-width H = O / stride becomes zero once CNT = 1.
The partner sends the half kept by this lane. -/
def kept (s lane O : ℕ) := (lane / O % 2) * (O / s)
def halve (s lane O : ℕ) (v : ℕ → ℕ → α) (base j : ℕ) :=
  stage op (high lane O) O (fun i => v i (kept s lane O + j)) base

def tsumP (L : ℕ) (v : ℕ → ℕ → α) (lane : ℕ) :=
  let s := stride L
  halve op s lane 1 (halve op s lane 2 (halve op s lane 4
    (halve op s lane 8 (halve op s lane 16 v)))) 0 0

def selected (s i : ℕ) :=
  kept s i 16 + (kept s i 8 + (kept s i 4 + (kept s i 2 + (kept s i 1 + 0))))

@[local grind =] lemma shuffle_trace (L : ℕ) (v : ℕ → ℕ → α) (i : ℕ) :
    tsumP op L v i = tplain op (fun a => v a (selected (stride L) i)) i := by rfl

/-- The six possible halving schedules, over all 32 physical lanes. -/
def Schedule : Prop := ∀ L : Fin 6, ∀ i : Fin 32,
    selected (stride L.val) i.val = tsum_token L.val i.val

instance : Decidable Schedule := inferInstanceAs (Decidable (∀ L : Fin 6, ∀ i : Fin 32,
    selected (stride L.val) i.val = tsum_token L.val i.val))

lemma schedule_table : Schedule := by decide

def ScheduleNat : Prop := ∀ L < 6, ∀ i < 32, selected (stride L) i = tsum_token L i
instance : Decidable ScheduleNat := inferInstanceAs (Decidable (∀ L < 6, ∀ i < 32,
    selected (stride L) i = tsum_token L i))

lemma schedule_nat : ScheduleNat := by decide

@[local grind =] lemma selected_token (L i : ℕ) (h : L ≤ 5) (hi : i < 32) :
    selected (stride L) i = tsum_token L i := by
      apply TundraAudit.Butterfly.schedule_nat
      · omega
      · aesop (add safe TundraAudit.Butterfly.schedule_nat)

lemma owner_token (L k : ℕ) (h : L ≤ 5) (hk : k < 2^L) :
    selected (stride L) (tsum_lane L k) = tsum_token L (tsum_lane L k) := by exact TundraAudit.Butterfly.selected_token L (TundraAudit.Butterfly.tsum_lane L k) h (TundraAudit.Butterfly.tsum_lane_lt_32 L k h hk)

@[local grind =] lemma selected_owner (L k : ℕ) (h : L ≤ 5) (hk : k < 2^L) :
    selected (stride L) (tsum_lane L k) = k := by
      have h_inst := TundraAudit.Butterfly.owner_token L k h hk
      simp only [h_inst]
      apply TundraAudit.Butterfly.tsum_token_lane_id

def single (v : ℕ → ℕ → α) (k i : ℕ) := tplain op (fun a => v a k) i

@[local grind =] lemma selected_trace (L : ℕ) (v : ℕ → ℕ → α) (i : ℕ) :
    tsumP op L v i = single op v (selected (stride L) i) i := by rfl

attribute [-simp] tsum_lane tsum_token tplain
attribute [local simp] selected_trace selected_owner
@[local grind =] lemma at_owner (L k : ℕ) (h : L ≤ 5) (hk : k < 2^L) (v : ℕ → ℕ → α) :
    tsumP op L v (tsum_lane L k) = single op v k (tsum_lane L k) := by
      have h_inst3 := TundraAudit.Butterfly.selected_owner L k h hk
      grind (splits := 4) (ematch := 3)

lemma owner_trace (L k : ℕ) (h : L ≤ 5) (hk : k < 2^L) (v : ℕ → ℕ → α) :
    tsumP op L v (tsum_lane L k) = tplain op (fun i => v i k) (tsum_lane L k) := by apply TundraAudit.Butterfly.at_owner <;> assumption

@[local grind =] lemma single_zero (hc : Comm op) (v : ℕ → ℕ → α) (k i : ℕ) :
    single op v k i = single op v k 0 := by
      have hc_1 := by unfold TundraAudit.Butterfly.Comm at hc; exact hc
      apply TundraAudit.Butterfly.tplain_lane_invariant; assumption

attribute [-simp] selected_trace
attribute [local simp] at_owner single_zero

lemma owner_zero (hc : Comm op) (L k : ℕ) (h : L ≤ 5) (hk : k < 2^L) (v : ℕ → ℕ → α) :
    tsumP op L v (tsum_lane L k) = single op v k 0 := by aesop (add safe TundraAudit.Butterfly.at_owner)

@[local simp] theorem tsum_eq_single_row_butterfly (hcomm : ∀ x y, op x y = op y x)
    (L k : ℕ) (h : L ≤ 5) (hk : k < 2^L) (v : ℕ → ℕ → α) :
    tsumP op L v (tsum_lane L k) = tplain op (fun i => v i k) 0 := by apply TundraAudit.Butterfly.owner_zero <;> assumption

theorem noncomm_butterfly_counterexample :
    tsumP (fun x _ => x) 1 (fun i _ => i) (tsum_lane 1 1) ≠
    tplain (fun x _ => x) (fun i => i) 0 := by
      intro h
      contradiction

/-! Each interleaved level sends half the remaining registers.
The final single-register levels each cost one shuffle. -/
def sends : ℕ → ℕ
  | 0 => 0
  | l+1 => 2^l + sends l
@[local simp] def moves_tsum (L : ℕ) := sends L + (5-L)
def moves_naive (L : ℕ) := 5 * 2^L

@[local simp] lemma send_count (L : ℕ) (h : L ≤ 5) : sends L = 2^L - 1 := by
  fun_induction TundraAudit.Butterfly.sends L <;> simp_all
  rename_i l h1
  fun_induction TundraAudit.Butterfly.sends l <;> simp_all
  rename_i l
  fun_induction TundraAudit.Butterfly.sends l <;> simp_all
  rename_i l
  fun_induction TundraAudit.Butterfly.sends l <;> simp_all
  rename_i l
  fun_induction TundraAudit.Butterfly.sends l <;> simp_all [TundraAudit.Butterfly.sends]

theorem moves_exact (L : ℕ) (h : L ≤ 5) : moves_tsum L = (2^L-1) + (5-L) := by aesop (add safe TundraAudit.Butterfly.send_count)

theorem shuffle_savings (L : ℕ) (h : 1 ≤ L) (hl : L ≤ 5) :
    moves_tsum L < moves_naive L := by
      (
        have := @Nat.pow_add
        have := @Nat.add_sub_of_le
        interval_cases L <;> first | omega | (norm_num at *; done) | decide

      )

theorem moves_eight : moves_tsum 3 = 9 ∧ moves_naive 3 = 40 := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl
theorem moves_sixteen : moves_tsum 4 = 16 ∧ moves_naive 4 = 80 ∧
    5 * moves_tsum 4 = moves_naive 4 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · rfl
theorem moves_thirty_two : moves_tsum 5 = 31 ∧ moves_naive 5 = 160 := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

/-- Fused and rounded multiplication are separate parameters. -/
def gr_ssp4_x_first (mul : α → α → α) (fma : α → α → α → α) (x y z w : α) :=
  fma w w (fma z z (fma y y (mul x x)))

def paired (sq : α → α) (x y z w : α) := op (op (sq x) (sq y)) (op (sq z) (sq w))

def blend (x y : ℕ) := (x+y)/2

theorem blend_comm (x y : ℕ) : blend x y = blend y x := by grind [TundraAudit.Butterfly.blend]

theorem contraction_order_matters :
    gr_ssp4_x_first Nat.mul (fun a b c => blend (a*b) c) 0 0 0 4 ≠
    paired blend (fun x => x*x) 0 0 0 4 := by
      intro h
      contradiction

@[local grind] def c₀ (t : ℕ) := t / 8 * 8
@[local grind] def ct (n t : ℕ) := min 8 (n - c₀ t)
@[local grind] def logWidth (c : ℕ) := if c ≤ 1 then 0 else if c ≤ 2 then 1 else if c ≤ 4 then 2 else 3

@[local simp, local grind =] theorem slice_index (t : ℕ) : c₀ t + t%8 = t := by grind

theorem slice_start (t : ℕ) (ht : t < 16) : c₀ t = 0 ∨ c₀ t = 8 := by grind

@[local grind .] theorem slice_inside (n t : ℕ) (ht : t < n) : t%8 < ct n t := by grind (splits := 4) (ematch := 3)

@[local grind .] theorem slice_limit (n t : ℕ) : ct n t ≤ 8 := by simp_all [TundraAudit.Butterfly.ct]

@[local grind .] lemma width_covers (c : ℕ) (hc : c ≤ 8) : c ≤ 2 ^ logWidth c := by grind

@[local grind .] lemma width_limit (c : ℕ) : logWidth c ≤ 5 := by grind

lemma slice_covered (n t : ℕ) : ct n t ≤ 2 ^ logWidth (ct n t) := by simp only [TundraAudit.Butterfly.width_covers, TundraAudit.Butterfly.slice_limit]

@[local grind .] lemma local_valid (n t : ℕ) (ht : t < n) : t%8 < 2 ^ logWidth (ct n t) := by
  have := @TundraAudit.Butterfly.slice_inside
  have h_inst := this n t ht
  have := @TundraAudit.Butterfly.slice_covered
  exact Nat.lt_of_lt_of_le h_inst (this _ _)

/-- A row of warp partials, with arbitrary deterministic row-local postprocessing. -/
@[local simp] def sliced (v : ℕ → ℕ → α) (n t : ℕ) :=
  let L := logWidth (ct n t)
  tsumP op L (fun i j => v i (c₀ t + j)) (tsum_lane L (t%8))

attribute [-simp] at_owner single_zero
attribute [local simp] local_valid width_limit

@[local simp] lemma local_reduction (hcomm : ∀ x y, op x y = op y x) (v : ℕ → ℕ → α)
    (n t : ℕ) (ht : t < n) :
    tsumP op (logWidth (ct n t)) v (tsum_lane (logWidth (ct n t)) (t%8)) =
    tplain op (fun i => v i (t%8)) 0 := by aesop (add safe TundraAudit.Butterfly.tsum_eq_single_row_butterfly)

@[local simp] theorem slice_reduction (hcomm : ∀ x y, op x y = op y x) (v : ℕ → ℕ → α)
    (n t : ℕ) (ht : t < n) : sliced op v n t = tplain op (fun i => v i t) 0 := by aesop (add safe TundraAudit.Butterfly.local_reduction)

theorem window8_batch_invariant {β : Type} (finish : α → β)
    (hcomm : ∀ x y, op x y = op y x) (v : ℕ → ℕ → α) (n t : ℕ) (_hn : n ≤ 16) (ht : t < n) :
    finish (sliced op v n t) = finish (sliced op (fun i _ => v i t) 1 0) := by aesop (add safe TundraAudit.Butterfly.slice_reduction)

/-! Coordinate checks for the numeric lane representation. In the
backward slice at offset O the relevant part of a lane is i mod (2 O). -/
abbrev Bits := Bool × Bool × Bool × Bool × Bool
def unpack (i : ℕ) : Bits := (high i 16, high i 8, high i 4, high i 2, high i 1)
def pack (b : Bits) : ℕ :=
  16*b.1.toNat + 8*b.2.1.toNat + 4*b.2.2.1.toNat + 2*b.2.2.2.1.toNat + b.2.2.2.2.toNat

abbrev BitsRoundTrip : Prop := ∀ a b c d e : Bool,
  pack (a,b,c,d,e) < 32 ∧ unpack (pack (a,b,c,d,e)) = (a,b,c,d,e)
abbrev LaneRoundTrip : Prop := ∀ i < 32, pack (unpack i) = i

theorem unpack_pack : BitsRoundTrip := by decide
theorem pack_unpack : LaneRoundTrip := by decide

def other (i o : ℕ) := if high i o then i % o else i % o + o
abbrev PartnerTable : Prop := ∀ i < 32, ∀ b < 5,
  let o := 2^b
  (i % (2*o)) ^^^ o = other i o

theorem xor_addresses : PartnerTable := by decide

/-- All warps and chunks can feed the same deterministic row epilogue,
including the eight-warp accumulation and the reciprocal square root. -/

theorem all_partials {ι : Type} (hcomm : ∀ x y, op x y = op y x)
    (v : ι → ℕ → ℕ → α) (n t : ℕ) (ht : t < n) :
    (fun w => sliced op (v w) n t) = (fun w => tplain op (fun i => v w i t) 0) := by
      funext x
      simp [hcomm, ht]

end TundraAudit.Butterfly
