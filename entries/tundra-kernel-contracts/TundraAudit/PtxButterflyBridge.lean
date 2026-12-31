-- SPDX-License-Identifier: MIT
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise

namespace TundraAudit.PtxBridge

abbrev Lane := Fin 32
abbrev Mask := Lane → Bool
def partner (l : Lane) (o : ℕ) : Lane := Fin.ofNat 32 (l.val ^^^ o)
abbrev offset (i : Fin 5) : ℕ := 16 >>> i.val

theorem partner_in_bounds (l : Lane) (o : ℕ) : (partner l o).val < 32 := by omega
abbrev XorLaws := ∀ l : Lane, ∀ i : Fin 5,
    (l.val ^^^ offset i) < 32 ∧
    partner (partner l (offset i)) (offset i) = l ∧
    partner l (offset i) ≠ l

theorem xor_check : decide XorLaws = true := by rfl

theorem xor_table : XorLaws := by simpa using TundraAudit.PtxBridge.xor_check

abbrev Hazard := ∀ t : Fin 32, 1 ≤ t.val →
    ∃ l : Lane, l.val < t.val ∧ t.val ≤ (partner l 16).val

theorem hazard_check : decide Hazard = true := by rfl

theorem divergent_branch_causes_inactive_lane_hazard : Hazard := by simpa using TundraAudit.PtxBridge.hazard_check

abbrev shfl_xor_valid (exec_mask member_mask : Mask) (l : Lane) (o : ℕ) : Prop :=
  exec_mask l = true ∧ member_mask l = true ∧
  (∀ a, member_mask a = true → exec_mask a = true) ∧ member_mask (partner l o) = true

theorem full_valid (e m : Mask) (h : ∀ l, e l = true ∧ m l = true)
    (l : Lane) (o : ℕ) : shfl_xor_valid e m l o := by grind (splits := 4) (ematch := 3)

def pow2_ceil (t : ℕ) := if t ≤ 1 then 1 else if t ≤ 2 then 2 else if t ≤ 4 then 4 else 8
def tsum_lane (p k : ℕ) := k * (32 / p)
def tsum_token (p l : ℕ) := l / (32 / p)
abbrev owner (t p k l : ℕ) := l = tsum_lane p k ∧ k < t

abbrev Routing := ∀ t : Fin 9, 1 ≤ t.val →
  let p := pow2_ceil t.val
  t.val ≤ p ∧ p ≤ 8 ∧
  ∀ k : Fin 8, k.val < p →
    tsum_lane p k.val < 32 ∧ tsum_token p (tsum_lane p k.val) = k.val ∧
    (owner t.val p k.val (tsum_lane p k.val) ↔ k.val < t.val)

theorem routing_check : decide Routing = true := by rfl

theorem window_owner_routing : Routing := by simpa using TundraAudit.PtxBridge.routing_check

variable {α : Type}
def pad (z : α) (t : ℕ) (v : ℕ → α) (k : ℕ) := if k < t then v k else z

@[simp]
theorem padding_zero (z : α) (v : ℕ → α) (t k : ℕ) (h : t ≤ k) :
    pad z t v k = z := by
      rw [TundraAudit.PtxBridge.pad]
      aesop (add safe TundraAudit.PtxBridge.pad)

theorem padding_live (z : α) (v : ℕ → α) (t k : ℕ) (h : k < t) :
    pad z t v k = v k := by
      rw [TundraAudit.PtxBridge.pad]
      aesop (add safe TundraAudit.PtxBridge.pad)

-- The store predicate does not participate in the shuffle control flow.

theorem full_warp_butterfly_zero_inactive_reads (e m : Mask) (h : ∀ l, e l = true ∧ m l = true)
    (t p : ℕ) (_ht : 1 ≤ t) (_hp : t ≤ p) (z : α) (v : ℕ → α)
    (l : Lane) (i : Fin 5) (k : ℕ) :
    shfl_xor_valid e m l (offset i) ∧
    (t ≤ k → k < p → pad z t v k = z) ∧
    (owner t p k l.val → k < t) := by
      refine ⟨?_, ?_⟩
      · apply TundraAudit.PtxBridge.full_valid; assumption
      · refine ⟨?_, ?_⟩
        · intro h1 h2
          apply TundraAudit.PtxBridge.padding_zero; assumption
        · intro h1
          aesop (add safe TundraAudit.PtxBridge.full_valid)

def orient (op : α → α → α) (b : Bool) : α → α → α :=
  if b then Function.swap op else op

theorem swap_comm (op : α → α → α) (hc : ∀ x y, op x y = op y x) :
    Function.swap op = op := by
      funext x x1
      simp [hc]

theorem orient_comm (op : α → α → α) (hc : ∀ x y, op x y = op y x) (b : Bool) :
    orient op b = op := by
      rw [TundraAudit.PtxBridge.orient]
      aesop (add safe TundraAudit.PtxBridge.orient)

-- Each leaf identifies both the source register and the source lane.
-- Normalize the order of the two operands only, never the grouping.
inductive Expr where
  | leaf (lane slot : ℕ)
  | fork (lo hi : Expr)
  deriving DecidableEq

@[simp]
def eval (op : α → α → α) (input : ℕ → ℕ → α) : Expr → α
  | .leaf l k => input l k
  | .fork a b => op (eval op input a) (eval op input b)

@[simp]
theorem normalize_pair (op : α → α → α) (hc : ∀ x y, op x y = op y x)
    (v : ℕ → ℕ → α) (hi : Bool) (a b : Expr) :
    eval op v (orient Expr.fork hi a b) = op (eval op v a) (eval op v b) := by
      fun_induction TundraAudit.PtxBridge.eval op v a <;> simp_all [TundraAudit.PtxBridge.orient]
      · rename_i l k
        aesop (add safe TundraAudit.PtxBridge.orient)
      · rename_i x b1 h h_1
        aesop (add safe TundraAudit.PtxBridge.orient)

abbrev Registers := ℕ → ℕ → Expr
def highBit (l o : ℕ) := decide (l &&& o ≠ 0)
def keep (h l o j : ℕ) := if highBit l o then j + h else j
def send (h l o j : ℕ) := if highBit l o then j else j + h

-- h=0 is tplain. Otherwise h is the number of retained registers.
def exchange (h o : ℕ) (v : Registers) (l j : ℕ) : Expr :=
  orient Expr.fork (highBit l o) (v l (keep h l o j))
    (v (l ^^^ o) (send h (l ^^^ o) o j))

def packed (p : ℕ) : Registers :=
  exchange 0 1 (exchange 0 2 (exchange (p/8) 4
    (exchange (p/4) 8 (exchange (p/2) 16 Expr.leaf))))

def merge (op : α → α → α) (o : ℕ) (v : ℕ → α) (i : ℕ) := op (v i) (v (i+o))
def tree (op : α → α → α) (v : ℕ → α) :=
  merge op 1 (merge op 2 (merge op 4 (merge op 8 (merge op 16 v)))) 0
def reference (k : ℕ) := tree Expr.fork (fun l => Expr.leaf l k)

abbrev Trees := ∀ ct : Fin 9, ∀ k : Fin 8, k.val < ct.val →
  let p := pow2_ceil ct.val
  packed p (tsum_lane p k.val) 0 = reference k.val

theorem trees_check : decide Trees = true := by decide

theorem packed_trace : Trees := by simpa using TundraAudit.PtxBridge.trees_check

theorem reference_eval (op : α → α → α) (v : ℕ → ℕ → α) (k : ℕ) :
    eval op v (reference k) = tree op (fun l => v l k) := by rfl

theorem packed_eval (op : α → α → α) (v : ℕ → ℕ → α) (ct : Fin 9) (k : Fin 8)
    (hk : k.val < ct.val) :
    eval op v (packed (pow2_ceil ct.val) (tsum_lane (pow2_ceil ct.val) k.val) 0) =
      tree op (fun l => v l k.val) := by
        rw [TundraAudit.PtxBridge.packed_trace]
        · apply TundraAudit.PtxBridge.reference_eval
        · aesop (add safe TundraAudit.PtxBridge.packed_trace)

-- One input per register. The contract argument allows either a pure magma
-- or the concrete rounded multiply followed by three fused multiply-adds.
def xFirst (op : α → α → α) (x y z w : α) := op (op (op x y) z) w
abbrev Row (α : Type) := ℕ → α
abbrev Contract (α : Type) := α → α → α → α → α

def threadValue (f : Contract α) (z : α) (cols tile tid : ℕ) (r : Row α) :=
  let c := tile * 1024 + 4 * tid
  if c < cols then f (r c) (pad z cols r (c+1)) (pad z cols r (c+2)) (pad z cols r (c+3)) else z

theorem tail_is_zero (f : Contract α) (z : α) (cols tile tid : ℕ) (r : Row α)
    (h : cols ≤ tile * 1024 + 4 * tid) : threadValue f z cols tile tid r = z := by fun_induction Nat.mul 4 tid <;> simp_all [TundraAudit.PtxBridge.threadValue]

theorem prefix_columns (cols tile i j : ℕ) (h : i ≤ j) (hj : tile * 1024 + 4*j < cols) :
    tile * 1024 + 4*i < cols := by omega

theorem warp_partition (tid : Fin 256) :
    tid.val / 32 < 8 ∧ 32 * (tid.val / 32) + tid.val % 32 = tid.val := by
      refine ⟨?_, ?_⟩
      · omega
      · omega

-- Project each thread's operations onto the rendezvous seen by the CTA.
inductive Action where
  | load | padZero | butterfly | store | skip | barrier | fold
  deriving DecidableEq

def schedule (load write finish : Bool) : List Action :=
  [if load then .load else .padZero, .butterfly, if write then .store else .skip,
   .barrier, if finish then .fold else .skip]

def barriers (a b c : Bool) :=
  (schedule a b c).filter (fun x => decide (x = .barrier))

abbrev Paths := ∀ a b c : Bool, barriers a b c = [.barrier]
theorem paths_check : decide Paths = true := by rfl

theorem all_paths_arrive : Paths := by simpa using TundraAudit.PtxBridge.paths_check

def barrierTrace (cols tile t p : ℕ) (tid : Fin 256) :=
  barriers (decide (tile*1024 + 4*tid.val < cols))
    (decide (owner t p (tsum_token p (tid.val%32)) (tid.val%32))) (decide (tid.val < t))

theorem uniform_barrier (cols tile t p : ℕ) (tid : Fin 256) :
    barrierTrace cols tile t p tid = [.barrier] := by apply TundraAudit.PtxBridge.all_paths_arrive

def fold8 (op : α → α → α) (r : ℕ → α) :=
  op (op (op (op (op (op (op (r 0) (r 1)) (r 2)) (r 3)) (r 4)) (r 5)) (r 6)) (r 7)

def serialFold (op : α → α → α) (z : α) (r : ℕ → α) :=
  op (op (op (op (op (op (op (op z (r 0)) (r 1)) (r 2)) (r 3)) (r 4)) (r 5)) (r 6)) (r 7)

theorem left_zero (op : α → α → α) (z : α) (hc : ∀ x y, op x y = op y x)
    (hz : ∀ x, op x z = x) (x : α) : op z x = x := by grind (splits := 4) (ematch := 3)

theorem serial_order (op : α → α → α) (z : α) (hc : ∀ x y, op x y = op y x)
    (hz : ∀ x, op x z = x) (r : ℕ → α) : serialFold op z r = fold8 op r := by
      rw [TundraAudit.PtxBridge.serialFold]
      aesop (add safe TundraAudit.PtxBridge.serialFold)

abbrev Batch (α : Type) := ℕ → Row α
def red (op : α → α → α) (z : α) (ct : Fin 9) (k : Fin 8) (v : Batch α) :=
  eval op (fun l j => pad (fun _ => z) ct.val v j l)
    (packed (pow2_ceil ct.val) (tsum_lane (pow2_ceil ct.val) k.val) 0)

@[simp]
theorem red_order (op : α → α → α) (z : α) (ct : Fin 9) (k : Fin 8) (v : Batch α)
    (hk : k.val < ct.val) : red op z ct k v = tree op (v k.val) := by
      rw [TundraAudit.PtxBridge.red]
      rw [← TundraAudit.PtxBridge.red]
      simp_all [TundraAudit.PtxBridge.red, TundraAudit.PtxBridge.packed_eval]
      rw [TundraAudit.PtxBridge.padding_live]
      aesop (add safe TundraAudit.PtxBridge.red)

def lanes (f : Contract α) (z : α) (cols tile w : ℕ) (r : Row α) (l : ℕ) :=
  threadValue f z cols tile (32*w+l) r

@[simp]
def window (op : α → α → α) (f : Contract α) (z : α) (cols tile : ℕ)
    (ct : Fin 9) (k : Fin 8) (b : Batch α) :=
  serialFold op z (fun w => red op z ct k (fun j => lanes f z cols tile w (b j)))

@[simp]
def rowOrder (op : α → α → α) (f : Contract α) (z : α) (cols tile : ℕ) (r : Row α) :=
  fold8 op (fun w => tree op (lanes f z cols tile w r))

theorem window_order (op : α → α → α) (f : Contract α) (z : α)
    (hc : ∀ x y, op x y = op y x) (hz : ∀ x, op x z = x)
    (cols tile : ℕ) (ct : Fin 9) (k : Fin 8) (b : Batch α) (hk : k.val < ct.val) :
    window op f z cols tile ct k b = rowOrder op f z cols tile (b k.val) := by aesop (add safe TundraAudit.PtxBridge.serial_order)

def base (t : ℕ) := 8 * (t / 8)
def localRow (t : ℕ) := Fin.ofNat 8 t
def width (n t : ℕ) := Fin.ofNat 9 (min 8 (n - base t))

theorem two_windows (t : ℕ) (h : t < 16) : base t = 0 ∨ base t = 8 := by
  rw [TundraAudit.PtxBridge.base]
  omega

@[simp]
theorem restore_row (t : ℕ) : base t + (localRow t).val = t := by
  rw [TundraAudit.PtxBridge.base]
  rw [← TundraAudit.PtxBridge.base]
  grind [TundraAudit.PtxBridge.base, TundraAudit.PtxBridge.localRow]

@[simp]
theorem slice_live (n t : ℕ) (h : t < n) : (localRow t).val < (width n t).val := by
  rw [TundraAudit.PtxBridge.width]
  rw [← TundraAudit.PtxBridge.width]
  rw [TundraAudit.PtxBridge.localRow]
  rw [TundraAudit.PtxBridge.width]
  rw [TundraAudit.PtxBridge.base]
  grind (splits := 4) (ematch := 3)

theorem slice_width (n t : ℕ) : (width n t).val = min 8 (n - base t) := by simp [TundraAudit.PtxBridge.width]

@[simp]
def sliced (op : α → α → α) (f : Contract α) (z : α) (cols tile n t : ℕ) (b : Batch α) :=
  window op f z cols tile (width n t) (localRow t) (fun j => b (base t + j))

theorem sliced_order (op : α → α → α) (f : Contract α) (z : α)
    (hc : ∀ x y, op x y = op y x) (hz : ∀ x, op x z = x)
    (cols tile n t : ℕ) (b : Batch α) (ht : t < n) :
    sliced op f z cols tile n t b = rowOrder op f z cols tile (b t) := by aesop (add safe TundraAudit.PtxBridge.serial_order)

theorem batch_invariance (op : α → α → α) (f : Contract α) (z : α)
    (_hc : ∀ x y, op x y = op y x) (_hz : ∀ x, op x z = x)
    (cols tile n t : ℕ) (b : Batch α) (_hn : n ≤ 16) (ht : t < n) :
    sliced op f z cols tile n t b = sliced op f z cols tile 1 0 (fun _ => b t) := by aesop (add safe TundraAudit.PtxBridge.sliced_order)

theorem tail_cta_batch_invariance (op : α → α → α) (z : α)
    (hc : ∀ x y, op x y = op y x) (hz : ∀ x, op x z = x)
    (cols tile n t : ℕ) (b : Batch α) (hn : n ≤ 16) (ht : t < n) :
    (∀ tid : Fin 256, barrierTrace cols tile (width n t).val (pow2_ceil (width n t).val) tid = [.barrier]) ∧
    sliced op (xFirst op) z cols tile n t b =
      sliced op (xFirst op) z cols tile 1 0 (fun _ => b t) := by
        refine ⟨?_, ?_⟩
        · intro tid
          apply TundraAudit.PtxBridge.uniform_barrier
        · apply TundraAudit.PtxBridge.batch_invariance <;> assumption

-- A single packed exchange uses the exact local keep register and the
-- partner's send register, even when the local lane has the highBit bit.

theorem exchange_eval (op : α → α → α) (hc : ∀ x y, op x y = op y x)
    (v : ℕ → ℕ → α) (h o : ℕ) (r : Registers) (l j : ℕ) :
    eval op v (exchange h o r l j) =
    op (eval op v (r l (keep h l o j)))
       (eval op v (r (l ^^^ o) (send h (l ^^^ o) o j))) := by apply TundraAudit.PtxBridge.normalize_pair; assumption

abbrev PrefixMask (t : ℕ) : Mask := fun l => decide (l.val < t)
abbrev InactiveRead := ∀ t : Fin 32, 1 ≤ t.val → ∃ l : Lane,
  PrefixMask t.val l = true ∧ PrefixMask t.val (partner l (offset 0)) = false ∧
  ¬shfl_xor_valid (PrefixMask t.val) (PrefixMask t.val) l (offset 0)

theorem inactive_check : decide InactiveRead = true := by decide

theorem prefix_mask_inactive_read : InactiveRead := by simpa using TundraAudit.PtxBridge.inactive_check

-- The normalizing swap cannot mask a wrong XOR index or a wrong slot.
abbrev Pairing := ∀ l : Lane, ∀ i : Fin 5,
  let o := offset i
  highBit (l.val ^^^ o) o = !highBit l.val o

theorem pairing_check : decide Pairing = true := by rfl

theorem opposite_direction : Pairing := by simpa using TundraAudit.PtxBridge.pairing_check

end TundraAudit.PtxBridge
