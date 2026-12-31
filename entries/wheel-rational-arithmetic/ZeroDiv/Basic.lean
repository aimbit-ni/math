-- SPDX-License-Identifier: MIT
import Mathlib.Tactic

/-!
# Total Rational Arithmetic with Division by Zero (`WheelQ`)

A concrete total arithmetic system over `ℚ` with globally defined division (including by zero),
implementing Carlström's algebraic **wheel of rationals** $\mathcal{W}(\mathbb{Q}) = \mathbb{Q} \cup \{\infty, \bot\}$:

1. **Division-by-zero semantics:**
   * for `a ≠ 0`: `(ofRat a) / 0 = inf` (unsigned projective infinity `∞`);
   * for `a = 0`: `0 / 0 = bot` (absorbing indeterminate element `⊥`).
2. **Single projective infinity (`+∞ = -∞ = inf`):**
   Exact rational zero `0 : ℚ` is unsigned (`+0 = -0`). Identifying `+∞` and `-∞` as a single
   point on the rational projective line $\mathbb{Q}\mathbf{P}^1$ makes inversion `x⁻¹` a total
   global involution (`(x⁻¹)⁻¹ = x`) satisfying `(x * y)⁻¹ = x⁻¹ * y⁻¹` unconditionally, while
   indeterminate forms (`0/0`, `∞ + ∞`, `0 * ∞`, `∞ / ∞`) map to the absorbing element `bot` (`⊥`).
3. **Totality:** all operations (`+`, `-`, `*`, `⁻¹`, `/`) are total over `WheelQ`.
-/

namespace ZeroDiv

/-- Carrier of extended rational wheel arithmetic:
    finite rationals `fin q`, projective infinity `inf` (`∞`),
    and absorbing indeterminate `bot` (`⊥`). -/
inductive WheelQ : Type where
  | fin (q : ℚ) : WheelQ
  | inf         : WheelQ
  | bot         : WheelQ
  deriving DecidableEq, Repr

namespace WheelQ

/-- Explicit rational embedding function `ofRat : ℚ → WheelQ` (injective by `ofRat_injective`). -/
def ofRat (q : ℚ) : WheelQ := fin q

instance : Coe ℚ WheelQ := ⟨ofRat⟩
instance : Zero WheelQ := ⟨fin 0⟩
instance : One WheelQ := ⟨fin 1⟩
instance (n : ℕ) [n.AtLeastTwo] : OfNat WheelQ n := ⟨fin (OfNat.ofNat n)⟩

@[simp] theorem zero_eq_fin : (0 : WheelQ) = fin 0 := rfl
@[simp] theorem one_eq_fin : (1 : WheelQ) = fin 1 := rfl
@[simp] theorem ofRat_eq_fin (q : ℚ) : ofRat q = fin q := rfl
@[simp] theorem ofNat_eq_fin (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : WheelQ) = fin (OfNat.ofNat n) := rfl

/-! ### Value Classification Predicates -/

/-- Finite rational value (`fin q`). -/
def IsFinite : WheelQ → Prop
  | fin _ => True
  | inf   => False
  | bot   => False

/-- Nonzero finite rational value (`fin q` with `q ≠ 0`) — the non-degenerate invertible locus. -/
def IsFiniteNonzero : WheelQ → Prop
  | fin q => q ≠ 0
  | inf   => False
  | bot   => False

/-- Non-finite value (`inf` or `bot`). -/
def IsSpecial (x : WheelQ) : Prop := ¬ x.IsFinite

instance : DecidablePred IsFinite
  | fin _ => isTrue trivial
  | inf   => isFalse not_false
  | bot   => isFalse not_false

instance : DecidablePred IsFiniteNonzero
  | fin q => inferInstanceAs (Decidable (q ≠ 0))
  | inf   => isFalse not_false
  | bot   => isFalse not_false

instance (x : WheelQ) : Decidable (IsSpecial x) :=
  inferInstanceAs (Decidable (¬ x.IsFinite))

@[simp] theorem isFinite_fin (q : ℚ) : (fin q).IsFinite := trivial
@[simp] theorem not_isFinite_inf : ¬ (inf : WheelQ).IsFinite := not_false
@[simp] theorem not_isFinite_bot : ¬ (bot : WheelQ).IsFinite := not_false

@[simp] theorem isFiniteNonzero_fin (q : ℚ) : (fin q).IsFiniteNonzero ↔ q ≠ 0 := Iff.rfl
@[simp] theorem not_isFiniteNonzero_zero : ¬ (0 : WheelQ).IsFiniteNonzero := by simp
@[simp] theorem not_isFiniteNonzero_inf : ¬ (inf : WheelQ).IsFiniteNonzero := not_false
@[simp] theorem not_isFiniteNonzero_bot : ¬ (bot : WheelQ).IsFiniteNonzero := not_false

theorem isFinite_iff_exists (x : WheelQ) : x.IsFinite ↔ ∃ q : ℚ, x = fin q := by
  cases x <;> simp

theorem isFiniteNonzero_iff_exists (x : WheelQ) :
    x.IsFiniteNonzero ↔ ∃ q : ℚ, q ≠ 0 ∧ x = fin q := by
  cases x <;> simp

theorem isFiniteNonzero_imp_isFinite {x : WheelQ} (h : x.IsFiniteNonzero) : x.IsFinite := by
  cases x <;> simp at h ⊢

/-! ### Total Operation Tables -/

/-- Total addition on `WheelQ`. -/
def add : WheelQ → WheelQ → WheelQ
  | fin a, fin b => fin (a + b)
  | fin _, inf   => inf
  | inf,   fin _ => inf
  | inf,   inf   => bot
  | bot,   _     => bot
  | _,     bot   => bot

/-- Total negation on `WheelQ` (`-inf = inf`, `-bot = bot`). -/
def neg : WheelQ → WheelQ
  | fin a => fin (-a)
  | inf   => inf
  | bot   => bot

/-- Total subtraction `x - y := x + (-y)`. -/
def sub (x y : WheelQ) : WheelQ := add x (neg y)

/-- Total multiplication on `WheelQ` (`0 * inf = bot`, `q * inf = inf` for `q ≠ 0`). -/
def mul : WheelQ → WheelQ → WheelQ
  | fin a, fin b => fin (a * b)
  | fin a, inf   => if a = 0 then bot else inf
  | inf,   fin b => if b = 0 then bot else inf
  | inf,   inf   => inf
  | bot,   _     => bot
  | _,     bot   => bot

/-- Total multiplicative inversion (`0⁻¹ = inf`, `inf⁻¹ = 0`, `bot⁻¹ = bot`). -/
def inv : WheelQ → WheelQ
  | fin a => if a = 0 then inf else fin a⁻¹
  | inf   => fin 0
  | bot   => bot

/-- Total division `x / y := x * y⁻¹` (defined for all denominators, including `0`). -/
def div (x y : WheelQ) : WheelQ := mul x (inv y)

instance : Add WheelQ := ⟨add⟩
instance : Neg WheelQ := ⟨neg⟩
instance : Sub WheelQ := ⟨sub⟩
instance : Mul WheelQ := ⟨mul⟩
instance : Inv WheelQ := ⟨inv⟩
instance : Div WheelQ := ⟨div⟩

theorem sub_eq_add_neg (x y : WheelQ) : x - y = x + (-y) := rfl
theorem div_eq_mul_inv (x y : WheelQ) : x / y = x * y⁻¹ := rfl

/-! ### Explicit Constructor Reduction Lemmas -/

@[simp] theorem fin_add_fin (a b : ℚ) : fin a + fin b = fin (a + b) := rfl
@[simp] theorem fin_add_inf (a : ℚ) : fin a + inf = inf := rfl
@[simp] theorem inf_add_fin (a : ℚ) : inf + fin a = inf := rfl
@[simp] theorem inf_add_inf : (inf : WheelQ) + inf = bot := rfl
@[simp] theorem bot_add (x : WheelQ) : bot + x = bot := by cases x <;> rfl
@[simp] theorem add_bot (x : WheelQ) : x + bot = bot := by cases x <;> rfl

@[simp] theorem neg_fin (a : ℚ) : -(fin a) = fin (-a) := rfl
@[simp] theorem neg_inf : -(inf : WheelQ) = inf := rfl
@[simp] theorem neg_bot : -(bot : WheelQ) = bot := rfl

@[simp] theorem fin_sub_fin (a b : ℚ) : fin a - fin b = fin (a - b) := by
  change fin (a + -b) = fin (a - b)
  rw [_root_.sub_eq_add_neg]

@[simp] theorem inf_sub_inf : (inf : WheelQ) - inf = bot := rfl

@[simp] theorem fin_mul_fin (a b : ℚ) : fin a * fin b = fin (a * b) := rfl
theorem fin_mul_inf (a : ℚ) : fin a * inf = if a = 0 then bot else inf := rfl
theorem inf_mul_fin (b : ℚ) : inf * fin b = if b = 0 then bot else inf := rfl
@[simp] theorem fin_zero_mul_inf : fin 0 * inf = bot := rfl
@[simp] theorem inf_mul_fin_zero : inf * fin 0 = bot := rfl
@[simp] theorem fin_mul_inf_of_ne_zero {a : ℚ} (ha : a ≠ 0) : fin a * inf = inf := if_neg ha
@[simp] theorem inf_mul_fin_of_ne_zero {b : ℚ} (hb : b ≠ 0) : inf * fin b = inf := if_neg hb
@[simp] theorem inf_mul_inf : (inf : WheelQ) * inf = inf := rfl
@[simp] theorem bot_mul (x : WheelQ) : bot * x = bot := by cases x <;> rfl
@[simp] theorem mul_bot (x : WheelQ) : x * bot = bot := by cases x <;> rfl

theorem inv_fin (a : ℚ) : (fin a)⁻¹ = if a = 0 then inf else fin a⁻¹ := rfl
@[simp] theorem inv_fin_zero : (fin 0)⁻¹ = inf := rfl
@[simp] theorem inv_zero : (0 : WheelQ)⁻¹ = inf := rfl
@[simp] theorem inv_fin_of_ne_zero {a : ℚ} (ha : a ≠ 0) : (fin a)⁻¹ = fin a⁻¹ := if_neg ha
@[simp] theorem inv_inf : (inf : WheelQ)⁻¹ = fin 0 := rfl
@[simp] theorem inv_bot : (bot : WheelQ)⁻¹ = bot := rfl

/-! ### Division-by-Zero Semantics (`a / 0` and `0 / 0`) -/

/-- Dividing any nonzero rational by zero yields projective infinity `inf`. -/
theorem div_zero_of_ne_zero {a : ℚ} (ha : a ≠ 0) : (fin a) / (fin 0) = inf := by
  change mul (fin a) (inv (fin 0)) = inf
  simp [mul, inv, ha]

/-- Zero divided by zero yields indeterminate `bot`. -/
@[simp] theorem fin_zero_div_fin_zero : (fin 0) / (fin 0) = bot := rfl

@[simp] theorem zero_div_zero : (0 : WheelQ) / (0 : WheelQ) = bot := rfl

/-- `inf / 0` remains `inf` (`∞ * ∞ = ∞`), whereas `inf / inf = bot`. -/
@[simp] theorem inf_div_zero : (inf : WheelQ) / 0 = inf := rfl
@[simp] theorem inf_div_fin_zero : (inf : WheelQ) / fin 0 = inf := rfl
@[simp] theorem inf_div_inf : (inf : WheelQ) / inf = bot := rfl
@[simp] theorem fin_div_inf (a : ℚ) : fin a / inf = fin 0 := by
  change fin a * fin 0 = fin 0
  simp

@[simp] theorem bot_div (x : WheelQ) : bot / x = bot := by
  change bot * x⁻¹ = bot
  simp

@[simp] theorem div_bot (x : WheelQ) : x / bot = bot := by
  change x * bot = bot
  simp

/-- Formal fraction `p / q` in `WheelQ` (defined for all `q : ℚ`, including `q = 0`). -/
def frac (p q : ℚ) : WheelQ := fin p / fin q

/-! ### Embedding `ℚ ↪ WheelQ`: Injectivity and Preservation of Field Operations -/

/-- The rational embedding `ofRat : ℚ → WheelQ` is injective. -/
theorem ofRat_injective : Function.Injective ofRat := by
  intro a b h
  injection h

@[simp] theorem ofRat_inj {a b : ℚ} : ofRat a = ofRat b ↔ a = b :=
  ofRat_injective.eq_iff

@[simp] theorem fin_inj {a b : ℚ} : fin a = fin b ↔ a = b :=
  ⟨fun h => by injection h, congrArg fin⟩

@[simp] theorem fin_ne_inf (a : ℚ) : fin a ≠ inf := fun h => by cases h
@[simp] theorem inf_ne_fin (a : ℚ) : inf ≠ fin a := fun h => by cases h
@[simp] theorem fin_ne_bot (a : ℚ) : fin a ≠ bot := fun h => by cases h
@[simp] theorem bot_ne_fin (a : ℚ) : bot ≠ fin a := fun h => by cases h
@[simp] theorem inf_ne_bot : (inf : WheelQ) ≠ bot := fun h => by cases h
@[simp] theorem bot_ne_inf : (bot : WheelQ) ≠ inf := fun h => by cases h

/-- Closure of `IsFiniteNonzero` under multiplication (`IsFiniteNonzero.mul`). -/
theorem IsFiniteNonzero.mul {x y : WheelQ}
    (hx : x.IsFiniteNonzero) (hy : y.IsFiniteNonzero) : (x * y).IsFiniteNonzero := by
  cases x <;> cases y <;> simp_all

@[simp] theorem isFiniteNonzero_inv_iff (x : WheelQ) :
    x⁻¹.IsFiniteNonzero ↔ x.IsFiniteNonzero := by
  cases x with
  | fin q =>
    by_cases hq : q = 0
    · subst hq; simp
    · simp [hq, inv_ne_zero hq]
  | inf => simp
  | bot => simp

theorem ofRat_zero : ofRat 0 = 0 := rfl
theorem ofRat_one : ofRat 1 = 1 := rfl
theorem ofRat_add (a b : ℚ) : ofRat (a + b) = ofRat a + ofRat b := rfl
theorem ofRat_neg (a : ℚ) : ofRat (-a) = -ofRat a := rfl
theorem ofRat_sub (a b : ℚ) : ofRat (a - b) = ofRat a - ofRat b := by
  simp [ofRat, fin_sub_fin]
theorem ofRat_mul (a b : ℚ) : ofRat (a * b) = ofRat a * ofRat b := rfl

/-- Preservation of rational inversion for `a ≠ 0`. -/
theorem ofRat_inv {a : ℚ} (ha : a ≠ 0) : ofRat a⁻¹ = (ofRat a)⁻¹ := by
  simp [ofRat, inv_fin_of_ne_zero ha]

/-- Preservation of ordinary rational division whenever `b ≠ 0`. -/
theorem ofRat_div (a : ℚ) {b : ℚ} (hb : b ≠ 0) : ofRat (a / b) = ofRat a / ofRat b := by
  change fin (a / b) = fin a * (fin b)⁻¹
  rw [inv_fin_of_ne_zero hb, fin_mul_fin, _root_.div_eq_mul_inv]

@[simp] theorem fin_div_fin_of_ne_zero (a : ℚ) {b : ℚ} (hb : b ≠ 0) :
    fin a / fin b = fin (a / b) :=
  (ofRat_div a hb).symm

/-- Contrast with Mathlib's `a / 0 = 0` junk-value convention on `ℚ`:
    for every `a : ℚ`, `ofRat (a / 0) ≠ ofRat a / ofRat 0` in `WheelQ`. -/
theorem ofRat_div_zero_ne (a : ℚ) : ofRat (a / 0) ≠ ofRat a / ofRat 0 := by
  by_cases ha : a = 0
  · subst ha
    decide
  · simp [div_zero_of_ne_zero ha]

/-- Kernel-checked evaluator tactic for concrete `WheelQ` expressions
    (unfolds `WheelQ` tables and normalizes `ℚ` literals without `native_decide`). -/
macro "wheel_eval" : tactic =>
  `(tactic| (
    (try simp only [zero_eq_fin, one_eq_fin, ofNat_eq_fin, ofRat_eq_fin,
      div_eq_mul_inv, sub_eq_add_neg,
      neg_fin, neg_inf, neg_bot,
      fin_add_fin, fin_add_inf, inf_add_fin, inf_add_inf, bot_add, add_bot,
      fin_mul_fin, fin_mul_inf, inf_mul_fin, inf_mul_inf, bot_mul, mul_bot,
      inv_fin, inv_inf, inv_bot,
      fin_inj, fin_ne_inf, inf_ne_fin, fin_ne_bot, bot_ne_fin, inf_ne_bot, bot_ne_inf])
    (try norm_num)
    (try simp only [zero_eq_fin, one_eq_fin, ofNat_eq_fin, ofRat_eq_fin,
      div_eq_mul_inv, sub_eq_add_neg,
      neg_fin, neg_inf, neg_bot,
      fin_add_fin, fin_add_inf, inf_add_fin, inf_add_inf, bot_add, add_bot,
      fin_mul_fin, fin_mul_inf, inf_mul_fin, inf_mul_inf, bot_mul, mul_bot,
      inv_fin, inv_inf, inv_bot,
      fin_inj, fin_ne_inf, inf_ne_fin, fin_ne_bot, bot_ne_fin, inf_ne_bot, bot_ne_inf])
    (try norm_num)
    (try simp only [zero_eq_fin, one_eq_fin, ofNat_eq_fin, ofRat_eq_fin,
      div_eq_mul_inv, sub_eq_add_neg,
      neg_fin, neg_inf, neg_bot,
      fin_add_fin, fin_add_inf, inf_add_fin, inf_add_inf, bot_add, add_bot,
      fin_mul_fin, fin_mul_inf, inf_mul_fin, inf_mul_inf, bot_mul, mul_bot,
      inv_fin, inv_inf, inv_bot,
      fin_inj, fin_ne_inf, inf_ne_fin, fin_ne_bot, bot_ne_fin, inf_ne_bot, bot_ne_inf])
    (try norm_num)))

end WheelQ
end ZeroDiv
