-- SPDX-License-Identifier: MIT
import MfAudit.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace MfAudit
namespace Grid

/-- D is extended by positive steps beyond the last table entry.
Only the prefix of length H is accessed on valid codes. -/
def base (R : ℕ) (D : ℕ → ℕ) (g : ℕ) := R * ∑ i ∈ Finset.range g, D i

def node (R : ℕ) (D : ℕ → ℕ) (m : ℕ) :=
  base R D (m / R) + m % R * D (m / R)

def signed (s : Bool) (k : ℕ) : ℤ := if s then -(k : ℤ) else k

theorem baseNext (R : ℕ) (D : ℕ → ℕ) (g : ℕ) :
    base R D (g + 1) = base R D g + R * D g := by grind [MfAudit.Grid.base, Finset.sum_range_succ]

attribute [local grind =] baseNext
attribute [local grind =] Nat.succ_div_of_mod_eq_zero Nat.succ_div_of_mod_ne_zero

lemma wrap (m R : ℕ) (h : (m+1)%R = 0) : m%R+1 = R := by grind [Nat.div_add_mod]

lemma inside (m R : ℕ) (h : (m+1)%R ≠ 0) : (m+1)%R = m%R+1 := by grind [Nat.div_add_mod]

attribute [local grind =] wrap inside

lemma stepWrap (R : ℕ) (D : ℕ → ℕ) (m : ℕ) (h : (m+1)%R = 0) :
    node R D (m+1) = node R D m + D (m/R) := by grind [MfAudit.Grid.node]

lemma stepInside (R : ℕ) (D : ℕ → ℕ) (m : ℕ) (h : (m+1)%R ≠ 0) :
    node R D (m+1) = node R D m + D (m/R) := by grind [MfAudit.Grid.node]

attribute [local grind =] stepWrap stepInside

lemma stepAlt (R : ℕ) (D : ℕ → ℕ) (m : ℕ) :
    (m+1)%R = 0 ∨ node R D (m+1) = node R D m + D (m/R) := by grind [MfAudit.Grid.node]
lemma stepAlt' (R : ℕ) (D : ℕ → ℕ) (m : ℕ) :
    (m+1)%R ≠ 0 ∨ node R D (m+1) = node R D m + D (m/R) := by grind [MfAudit.Grid.node]

section Join
local grind_pattern stepAlt => node R D (m+1)
local grind_pattern stepAlt' => node R D (m+1)
lemma changeAt (R : ℕ) (D : ℕ → ℕ) (m : ℕ) :
    node R D (m+1) - node R D m = D (m/R) ∧ node R D m ≤ node R D (m+1) := by
      refine ⟨?_, ?_⟩
      · grind [MfAudit.Grid.node]
      · grind
local grind_pattern changeAt => node R D (m+1)
lemma stepReverse (R : ℕ) (D : ℕ → ℕ) (m : ℕ) :
    node R D m + D (m/R) = node R D (m+1) := by grind
attribute [local simp] stepReverse
theorem nodeStep (R : ℕ) (D : ℕ → ℕ) (m : ℕ) (hr : 0 < R) :
    node R D (m + 1) = node R D m + D (m / R) := by simpa using MfAudit.Grid.stepReverse

end Join
attribute [local grind =] nodeStep

lemma nodeLT (R : ℕ) (D : ℕ → ℕ) (hr : 0 < R) (hd : ∀ i, 0 < D i) (m : ℕ) :
    node R D m < node R D (m+1) := by grind

theorem nodeStrict (R : ℕ) (D : ℕ → ℕ) (hr : 0 < R) (hd : ∀ i, 0 < D i) :
    StrictMono (node R D) := by
      apply _root_.strictMono_nat_of_lt_succ
      intro n
      (apply MfAudit.Grid.nodeLT <;> assumption)

lemma nodeInj (R : ℕ) (D : ℕ → ℕ) (hr : 0 < R) (hd : ∀ i, 0 < D i) :
    Function.Injective (node R D) := by exact StrictMono.injective (MfAudit.Grid.nodeStrict R D hr hd)

lemma signedEq (s t : Bool) (x y : ℕ) (hn : signed s x ≠ 0)
    (he : signed s x = signed t y) : s = t ∧ x = y := by
      refine ⟨?_, ?_⟩
      · grind [MfAudit.Grid.signed]
      · grind [MfAudit.Grid.signed]

theorem nodeEq (R : ℕ) (D : ℕ → ℕ) (hr : 0 < R) (hd : ∀ i, 0 < D i)
    (m n : ℕ) (he : node R D m = node R D n) : m = n := by (apply MfAudit.Grid.nodeInj <;> assumption)

attribute [local grind →] signedEq
local grind_pattern nodeEq => node R D m, node R D n

theorem codeUnique (R : ℕ) (D : ℕ → ℕ) (hr : 0 < R) (hd : ∀ i, 0 < D i)
    (s t : Bool) (m n : ℕ) (hn : signed s (node R D m) ≠ 0)
    (he : signed s (node R D m) = signed t (node R D n)) :
    s = t ∧ m = n := by
      refine ⟨?_, ?_⟩
      · · grind
      · · grind

lemma lastDiv (R H : ℕ) (hr : 0 < R) (hh : 0 < H) : (R*H-1)/R = H-1 := by
  apply Nat.div_eq_of_lt_le
  · grind [_root_.one_mul, Nat.sub_one_mul, _root_.sub_mul, _root_.sub_one_mul, _root_.mul_one, Nat.le_sub_one_of_lt, Int.le_sub_one_of_lt, Nat.sub_mul, _root_.mul_sub, Nat.mul_sub_right_distrib, _root_.sub_eq_add_neg, _root_.mul_comm, _root_.mul_sub_right_distrib, _root_.add_mul, Int.sub_mul, _root_.mul_neg]
  · refine Nat.sub_one_lt_of_le (mul_pos hr hh) ?_
    grind [MfAudit.Grid.base, Finset.sum_range_succ]

lemma boundary (R H : ℕ) (D : ℕ → ℕ) (hr : 0 < R) :
    node R D (R*H) = R * ∑ i ∈ Finset.range H, D i := by
      simp [MfAudit.Grid.node]
      simp (disch := positivity) [MfAudit.Grid.base]

attribute [local grind =] lastDiv boundary

lemma nodeAddBack (R : ℕ) (D : ℕ → ℕ) (k : ℕ) (hk : 0 < k) :
    node R D (k-1+1) = node R D k := by grind
attribute [local grind =] nodeAddBack
section Previous
lemma prevStep (R : ℕ) (D : ℕ → ℕ) (k : ℕ) (hr : 0 < R) :
    node R D (k-1+1) = node R D (k-1) + D ((k-1)/R) := by (apply MfAudit.Grid.nodeStep <;> assumption)
local grind_pattern prevStep => node R D (k-1)
lemma addPrev (R : ℕ) (D : ℕ → ℕ) (k : ℕ) (hr : 0 < R) (hk : 0 < k) :
    node R D (k-1) + D ((k-1)/R) = node R D k := by grind
attribute [local grind =] addPrev


local grind_pattern addPrev => node R D (k-1)
lemma prevReverse (R : ℕ) (D : ℕ → ℕ) (k : ℕ) (hr : 0 < R) (hk : 0 < k) :
    node R D k - D ((k-1)/R) = node R D (k-1) := by grind
lemma nodePrev (R : ℕ) (D : ℕ → ℕ) (k : ℕ) (hr : 0 < R) (hk : 0 < k) :
    node R D (k-1) = node R D k - D ((k-1)/R) := by (rw [MfAudit.Grid.prevReverse] <;> positivity)

end Previous
attribute [local grind =] nodePrev
lemma prodPos (R H : ℕ) (hr : 0 < R) (hh : 0 < H) : 0 < R*H := by positivity
local grind_pattern prodPos => R*H

attribute [local simp] nodePrev lastDiv boundary
lemma topReverse (R H : ℕ) (D : ℕ → ℕ) (hr : 0 < R) (hh : 0 < H) :
    R * (∑ i ∈ Finset.range H, D i) - D (H - 1) = node R D (R * H - 1) := by simp (disch := positivity)
theorem lastNode (R H : ℕ) (D : ℕ → ℕ) (hr : 0 < R) (hh : 0 < H) :
    node R D (R * H - 1) = R * (∑ i ∈ Finset.range H, D i) - D (H - 1) := by (rw [MfAudit.Grid.topReverse] <;> positivity)

def stepU (H g : ℕ) : ℕ := if g ≤ H / 2 then 1 else 2

attribute [local grind =] Finset.sum_range_succ
lemma uSucc (H g : ℕ)
    (ih : (∑ i ∈ Finset.range g, stepU H i) = g + (g - (H / 2 + 1))) :
    (∑ i ∈ Finset.range (g+1), stepU H i) = g+1 + (g+1 - (H / 2 + 1)) := by grind [MfAudit.Grid.stepU]

def prefixU (H g : ℕ) := g + (g - (H/2+1))

lemma prefixStep (H g : ℕ) : prefixU H (g+1) = prefixU H g + stepU H g := by grind [MfAudit.Grid.prefixU, MfAudit.Grid.stepU]
attribute [local grind =] prefixStep
lemma prefixSum (H g : ℕ) : (∑ i ∈ Finset.range g, stepU H i) = prefixU H g := by
  apply Finset.sum_range_induction
  · grind [MfAudit.Grid.prefixU]
  · intro k
    intro h
    apply MfAudit.Grid.prefixStep

theorem uPrefix (H g : ℕ) :
    (∑ i ∈ Finset.range g, stepU H i) = g + (g - (H / 2 + 1)) := by apply MfAudit.Grid.prefixSum

attribute [local grind =] uPrefix
attribute [local grind =] Nat.div_add_mod
attribute [local grind =] Nat.mul_sub_left_distrib
attribute [local simp] uPrefix Nat.mul_sub_left_distrib Nat.mul_add
lemma baseExpand (R H g : ℕ) : base R (stepU H) g = R * (∑ i ∈ Finset.range g, stepU H i) := by rfl
attribute [local simp] baseExpand
lemma uBase (R H g : ℕ) :
    base R (stepU H) g = R * g + (R*g - R*(H/2+1)) := by simpa using MfAudit.Grid.uPrefix
attribute [local grind =] uBase
lemma divMul (m R : ℕ) : R*(m/R) + m%R = m := by grind (splits := 4) (ematch := 3)
local grind_pattern divMul => m/R
lemma nextRange (m R : ℕ) (hr : 0 < R) : m < R*(m/R+1) := by (apply Nat.lt_mul_div_succ <;> assumption)
lemma rangeMono (m R k : ℕ) (h : m/R ≤ k) : R*(m/R+1) ≤ R*(k+1) := by (gcongr <;> first | assumption | omega | positivity | linarith)
local grind_pattern nextRange => m/R
local grind_pattern rangeMono => m/R, R*(k+1)
lemma kneeLow (m R k : ℕ) (hr : 0 < R) (h : m/R ≤ k) : m < R*(k+1) := by grind (splits := 4) (ematch := 3)
lemma kneeHigh (m R k : ℕ) (h : ¬ m/R ≤ k) : R*(k+1) ≤ R*(m/R) := by (gcongr <;> omega)
local grind_pattern kneeLow => m/R, R*(k+1)
local grind_pattern kneeHigh => m/R, R*(k+1)
attribute [local grind] stepU node decodeU
lemma uIn (R H m : ℕ) (hr : 0 < R) (h : m/R ≤ H/2) :
    node R (stepU H) m = decodeU (R * (H / 2 + 1)) m := by grind [MfAudit.Grid.node]
lemma upperArithmetic (a b c m : ℕ) (he : a+b = m) (hl : c ≤ a) :
    a + (a-c) + b*2 = decodeU c m := by
      subst he
      grind
local grind_pattern upperArithmetic => a + (a-c), decodeU c m, b*2
lemma uAboveBase (R H m : ℕ) (hr : 0 < R) (h : ¬ m/R ≤ H/2) :
    base R (stepU H) (m/R) + m%R*2 = decodeU (R*(H/2+1)) m := by grind
local grind_pattern uAboveBase => node R (stepU H) m
lemma uOut (R H m : ℕ) (hr : 0 < R) (h : ¬ m/R ≤ H/2) :
    node R (stepU H) m = decodeU (R * (H / 2 + 1)) m := by grind
attribute [local grind =] uIn uOut
local grind_pattern uIn => node R (stepU H) m
local grind_pattern uOut => node R (stepU H) m
lemma valueReverse (H R m : ℕ) (hr : 0 < R) :
    m + (m - R*(H/2+1)) = node R (stepU H) m := by grind
attribute [local simp] valueReverse
lemma uValue (H R m : ℕ) (hr : 0 < R) :
    node R (stepU H) m = m + (m - R*(H/2+1)) := by (rw [MfAudit.Grid.valueReverse] <;> positivity)
theorem uClosed (H R m : ℕ) (hr : 0 < R) :
    node R (stepU H) m = decodeU (R * (H / 2 + 1)) m := by (apply MfAudit.Grid.uValue <;> assumption)

/-- Shift the knee itself too. In particular MF4 never needs z = 6. -/
def zMag (knee m : ℕ) := if m < knee then m else m - knee / 2
def shift (knee m : ℕ) : ℕ := if m < knee then 0 else 1

theorem narrow (k m : ℕ) :
    decodeU (2*k) m = zMag (2*k) m * 2 ^ shift (2*k) m ∧ shift (2*k) m ≤ 1 := by
      refine ⟨?_, ?_⟩
      · grind [MfAudit.decodeU, MfAudit.Grid.zMag, MfAudit.Grid.shift]
      · grind [MfAudit.Grid.shift]

def layout (p : MfParams) (z witness : ℕ) : Bool :=
  p.H * p.R == 2^(p.w-1) && p.m0 == 2^(p.w-2) + p.R &&
  p.m0 == p.R * (p.H/2 + 1) && p.m0 % 2 == 0 &&
  p.kmax == p.R * (3*p.H/2 - 1) - 2 && decodeU p.m0 (p.H*p.R-1) == p.kmax &&
  witness < p.H*p.R && zMag p.m0 witness == z && z < (if p.w ≤ 8 then 128 else 32768)

theorem tableOne : layout mf4Params 5 5 ∧ layout mf6Params 21 31 ∧
    layout mf8Params 91 127 ∧ layout mf16Params 24063 32767 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · rfl
          · rfl

theorem maxima (m : ℕ) :
    (m < 8 → zMag 6 m ≤ 5) ∧ (m < 32 → zMag 20 m ≤ 21) ∧
    (m < 128 → zMag 72 m ≤ 91) ∧ (m < 32768 → zMag 17408 m ≤ 24063) := by
      refine ⟨?_, ?_⟩
      · intro h
        grind [MfAudit.Grid.zMag]
      · refine ⟨?_, ?_⟩
        · intro h
          grind [MfAudit.Grid.zMag]
        · refine ⟨?_, ?_⟩
          · intro h
            grind [MfAudit.Grid.zMag]
          · intro h
            grind [MfAudit.Grid.zMag]

/-- W signed bits suffice but W-1 do not. -/
def width (a w : ℕ) : Bool := 2^(w-2) ≤ a && a < 2^(w-1)
def capacity (k b n : ℕ) : Bool := n*k*k < 2^(b-1) && 2^(b-1) ≤ (n+1)*k*k
def dotBounds (k w i j : ℕ) : Bool :=
  width (4096*k*k) w && capacity k 32 i && capacity k 64 j

theorem tableTwo :
    dotBounds 8 20 33554431 144115188075855871 ∧
    dotBounds 42 24 1217394 5228668955133092 ∧
    dotBounds 182 29 64831 278449826013004 ∧
    dotBounds 48126 45 0 3982265335 ∧ 48126^2 = (2316111876 : ℕ) := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · rfl
          · refine ⟨?_, ?_⟩
            · rfl
            · rfl

def accMax (N k : ℕ) := N*k*182*256*15*2^15
def scaledMax (N k : ℕ) := accMax N k * 753656 * (2^24-1)

theorem tableFour :
    width (scaledMax 4096 8) 94 ∧ width (scaledMax 4096 42) 97 ∧
    width (scaledMax 4096 182) 99 := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · rfl

theorem cudaWidths :
    width (accMax 65536 8) 55 ∧ width (scaledMax 65536 8) 98 ∧
    width (accMax 65536 42) 57 ∧ width (scaledMax 65536 42) 101 ∧
    width (accMax 65536 182) 59 ∧ width (scaledMax 65536 182) 103 := by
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
              · rfl

def rowD (g : ℕ) : ℕ := 2 ^ ((g-1)/2)
def rowBase : ℕ → ℕ
  | 0 => 0
  | g+1 => rowBase g + 8 * rowD g
def rowQ (i : ℕ) := rowBase (i/8) + i%8 * rowD (i/8)

lemma firstRows : decide (∀ i : Fin 24, rowQ i = i.val) = true := by rfl

lemma firstExact : ∀ i : Fin 24, rowQ i = i.val := by simpa using MfAudit.Grid.firstRows
attribute [local grind =] firstExact
theorem rowEndpoints : (∀ i : Fin 24, rowQ i = i.val) ∧ rowQ 255 = 753656 := by
  refine ⟨?_, ?_⟩
  · intro i
    apply MfAudit.Grid.firstExact
  · aesop (add safe MfAudit.Grid.firstExact)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma allRows : decide (∀ i : Fin 255, 16 ≤ rowQ i →
    2048 * rowQ i ≤ 63487 * (rowQ (i.val+1) - rowQ i) ∧
    12 * (rowQ (i.val+1) - rowQ i) ≤ rowQ i) = true := by · rfl

/-- Inequalities are cross-multiplied to retain exact relative steps. -/
theorem rowBounds : ∀ i : Fin 255, 16 ≤ rowQ i →
    2048 * rowQ i ≤ 63487 * (rowQ (i.val+1) - rowQ i) ∧
    12 * (rowQ (i.val+1) - rowQ i) ≤ rowQ i := by simpa using MfAudit.Grid.allRows

@[simp] lemma q24 : rowQ 24 = 24 := by rfl
@[simp] lemma q25 : rowQ 25 = 26 := by rfl

theorem rowSharp :
    rowQ 247 = 507896 ∧ rowQ 248 = 524280 ∧
    2048 * rowQ 247 = 63487 * (rowQ 248 - rowQ 247) ∧
    rowQ 24 = 24 ∧ rowQ 25 = 26 ∧ 12 * (rowQ 25 - rowQ 24) = rowQ 24 ∧
    83 * rowQ 24 < 1000 * (rowQ 25 - rowQ 24) := by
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
                · rfl
                · norm_num

@[simp] lemma tileSum (a : List (List ℤ)) : (a.map List.sum).sum = a.flatten.sum := by simpa using List.sum_flatten

lemma permSum (a b : List (List ℤ)) (h : a.flatten.Perm b.flatten) :
    a.flatten.sum = b.flatten.sum := by exact List.Perm.sum_eq ‹_›

attribute [local grind →] permSum
/-- Entries are the exact signed product contributions. Each inner list is a tile. -/
theorem reproducible {α : Type} (CVT : ℤ → α) (a b : List (List ℤ))
    (h : a.flatten.Perm b.flatten) :
    CVT (a.map List.sum).sum = CVT (b.map List.sum).sum := by grind (splits := 4) (ematch := 3)

/-- Binary32 nearest-even restricted to integer inputs with magnitude ≤ 2^25.
Above 2^24 the spacing is two. -/
def f32Int (x : ℤ) : ℤ :=
  if x.natAbs ≤ 16777216 then x else 2 * ((x + 1) / 2 - (if x % 4 = 1 then 1 else 0))
def fadd (x y : ℤ) := f32Int (x+y)

theorem reassociationFails :
    fadd (fadd 16777216 1) (-16777216) = 0 ∧
    fadd 16777216 (fadd 1 (-16777216)) = 1 := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

section Bounds

/-- Each contribution can include a block weight and an activation scale. -/
lemma triangle (N : ℕ) (f : ℕ → ℤ) :
    |∑ i ∈ Finset.range N, f i| ≤ ∑ i ∈ Finset.range N, |f i| := by apply Finset.abs_sum_le_sum_abs

lemma sumCap (N : ℕ) (f : ℕ → ℤ) (b : ℤ)
    (h : ∀ i ∈ Finset.range N, |f i| ≤ b) :
    (∑ i ∈ Finset.range N, |f i|) ≤ (Finset.range N).card • b := by (apply Finset.sum_le_card_nsmul <;> assumption)

local grind_pattern triangle => ∑ i ∈ Finset.range N, f i
local grind_pattern sumCap => ∑ i ∈ Finset.range N, f i, (N : ℤ) * b

lemma factors (N : ℕ) (b : ℤ) : (Finset.range N).card • b = (N : ℤ) * b := by norm_num
attribute [local grind =] factors

theorem accumulatorEnvelope (N : ℕ) (f : ℕ → ℤ) (b : ℤ)
    (h : ∀ i ∈ Finset.range N, |f i| ≤ b) :
    |∑ i ∈ Finset.range N, f i| ≤ (N : ℤ) * b := by grind (splits := 4) (ematch := 3)

lemma absProduct (a b k : ℤ) (ha : |a| ≤ k) (hb : |b| ≤ k) :
    |a| * |b| ≤ k*k := by
      apply Int.mul_le_mul
      · aesop (add safe Int.mul_le_mul)
      · aesop (add safe Int.mul_le_mul)
      · simpa using Int.mul_le_mul
      · grind (splits := 4) (ematch := 3)
attribute [local simp] abs_mul
theorem productEnvelope (a b k : ℤ) (ha : |a| ≤ k) (hb : |b| ≤ k) :
    |a*b| ≤ k*k := by aesop (add safe MfAudit.Grid.absProduct)

end Bounds

end Grid
end MfAudit
