-- SPDX-License-Identifier: MIT
import ZeroDiv.Basic

/-!
# Algebraic Laws, Exact Applicability Domains, and Counterexamples in `WheelQ`

For nine classical ring/field laws over `WheelQ = ℚ ∪ {∞, ⊥}`, this module establishes:
1. Unconditional identities where valid everywhere (`Laws 6, 8`), exact necessary-and-sufficient (`↔`)
   domains where proved (`Laws 1, 2` pointwise and universal; `Laws 3, 7` universal; `Laws 4, 9` pointwise),
   and two sufficient regimes for common-denominator addition (`Law 5`, including finite zero denominators).
2. Formal proofs under sufficient hypotheses.
3. Kernel-checked counterexamples refuting the unconditional statements.
4. Carlström's unconditional wheel identities (`wheel_add_mul`, `wheel_add_mul_div`).
-/

namespace ZeroDiv
namespace WheelQ

/-! ## Commutative Monoid Structure and Law 8 (Associativity of `+` and `*`) -/

/-- Addition on `WheelQ` is unconditionally commutative. -/
theorem add_comm (a b : WheelQ) : a + b = b + a := by
  cases a <;> cases b <;> simp [_root_.add_comm]

/-- **Law 8a (unconditional):** addition on `WheelQ` is associative everywhere. -/
theorem add_assoc (a b c : WheelQ) : (a + b) + c = a + (b + c) := by
  cases a <;> cases b <;> cases c <;> simp [_root_.add_assoc]

/-- `0` is a left additive identity across all of `WheelQ` (including `0 + ∞ = ∞` and `0 + ⊥ = ⊥`). -/
@[simp] theorem zero_add (a : WheelQ) : 0 + a = a := by
  cases a <;> simp

/-- `0` is a right additive identity across all of `WheelQ`. -/
@[simp] theorem add_zero (a : WheelQ) : a + 0 = a := by
  cases a <;> simp

instance : AddCommMonoid WheelQ where
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  nsmul := nsmulRec
  add_comm := add_comm

/-- Multiplication on `WheelQ` is unconditionally commutative. -/
theorem mul_comm (a b : WheelQ) : a * b = b * a := by
  cases a <;> cases b <;> simp [fin_mul_inf, inf_mul_fin, _root_.mul_comm]

/-- **Law 8b (unconditional):** multiplication on `WheelQ` is associative everywhere. -/
theorem mul_assoc (a b c : WheelQ) : (a * b) * c = a * (b * c) := by
  cases a with
  | fin q =>
    cases b with
    | fin r =>
      cases c with
      | fin s => simp [_root_.mul_assoc]
      | inf =>
        by_cases hq : q = 0 <;> by_cases hr : r = 0
        · subst hq hr; simp
        · subst hq; simp [hr]
        · subst hr; simp
        · simp [hq, hr, mul_ne_zero hq hr]
      | bot => simp
    | inf =>
      cases c with
      | fin s =>
        by_cases hq : q = 0 <;> by_cases hs : s = 0
        · subst hq hs; simp
        · subst hq; simp [hs]
        · subst hs; simp [hq]
        · simp [hq, hs]
      | inf =>
        by_cases hq : q = 0
        · subst hq; simp
        · simp [hq]
      | bot => simp
    | bot => simp
  | inf =>
    cases b with
    | fin r =>
      cases c with
      | fin s =>
        by_cases hr : r = 0 <;> by_cases hs : s = 0
        · subst hr hs; simp
        · subst hr; simp
        · subst hs; simp [hr]
        · simp [hr, hs, mul_ne_zero hr hs]
      | inf =>
        by_cases hr : r = 0
        · subst hr; simp
        · simp [hr]
      | bot => simp
    | inf =>
      cases c with
      | fin s =>
        by_cases hs : s = 0
        · subst hs; simp
        · simp [hs]
      | inf => simp
      | bot => simp
    | bot => simp
  | bot => simp

/-- `1` is a left multiplicative identity across all of `WheelQ` (`1 * ∞ = ∞`, `1 * ⊥ = ⊥`). -/
@[simp] theorem one_mul (a : WheelQ) : 1 * a = a := by
  cases a <;> simp

/-- `1` is a right multiplicative identity across all of `WheelQ`. -/
@[simp] theorem mul_one (a : WheelQ) : a * 1 = a := by
  cases a <;> simp

instance : CommMonoid WheelQ where
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm

/-! ## Law 6: Inversion of Products and Double Inversion (Both Unconditional) -/

/-- **Law 6a (unconditional):** double inversion is the identity for every `a : WheelQ`,
    including `(0⁻¹)⁻¹ = ∞⁻¹ = 0`, `(∞⁻¹)⁻¹ = 0⁻¹ = ∞`, and `(⊥⁻¹)⁻¹ = ⊥`. -/
@[simp] theorem inv_inv (a : WheelQ) : (a⁻¹)⁻¹ = a := by
  cases a with
  | fin q =>
    by_cases hq : q = 0
    · subst hq; simp
    · simp [hq, inv_ne_zero hq]
  | inf => simp
  | bot => simp

instance : InvolutiveInv WheelQ where
  inv_inv := inv_inv

/-- **Law 6b (unconditional):** `(a * b)⁻¹ = a⁻¹ * b⁻¹` holds everywhere on `WheelQ`. -/
theorem mul_inv (a b : WheelQ) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  cases a with
  | fin q =>
    cases b with
    | fin r =>
      by_cases hq : q = 0 <;> by_cases hr : r = 0
      · subst hq hr; simp
      · subst hq; simp [hr, inv_ne_zero hr]
      · subst hr; simp [hq, inv_ne_zero hq]
      · rw [fin_mul_fin, inv_fin_of_ne_zero (mul_ne_zero hq hr),
            inv_fin_of_ne_zero hq, inv_fin_of_ne_zero hr, fin_mul_fin,
            _root_.mul_inv_rev, _root_.mul_comm]
    | inf =>
      by_cases hq : q = 0
      · subst hq; simp
      · simp [hq]
    | bot => simp
  | inf =>
    cases b with
    | fin r =>
      by_cases hr : r = 0
      · subst hr; simp
      · simp [hr]
    | inf => simp
    | bot => simp
  | bot => simp

/-- Unconditional compound-fraction identity `(a / b) / (c / d) = (a * d) / (b * c)`. -/
theorem div_div_eq_mul_div (a b c d : WheelQ) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ac_rfl

/-! ## Law 4: Self-Division (`a / a`) -/

/-- For finite nonzero `a`, `a / a = 1`. -/
theorem div_self_of_isFiniteNonzero {a : WheelQ} (ha : a.IsFiniteNonzero) : a / a = 1 := by
  cases a with
  | fin q =>
    simp only [isFiniteNonzero_fin] at ha
    rw [fin_div_fin_of_ne_zero q ha, div_self ha, one_eq_fin]
  | inf => cases ha
  | bot => cases ha

/-- Outside `IsFiniteNonzero` (`a ∈ {0, ∞, ⊥}`), `a / a = bot`. -/
theorem div_self_eq_bot_of_not_isFiniteNonzero {a : WheelQ} (ha : ¬ a.IsFiniteNonzero) :
    a / a = bot := by
  cases a with
  | fin q =>
    simp only [isFiniteNonzero_fin, not_not] at ha
    subst ha
    rfl
  | inf => rfl
  | bot => rfl

/-- **Law 4 (exact domain):** `a / a = 1 ↔ a.IsFiniteNonzero`. -/
theorem div_self_eq_one_iff (a : WheelQ) : a / a = 1 ↔ a.IsFiniteNonzero := by
  constructor
  · intro h
    by_contra ha
    rw [div_self_eq_bot_of_not_isFiniteNonzero ha] at h
    cases h
  · exact div_self_of_isFiniteNonzero

/-- Counterexamples to unconditional `a / a = 1` at `0`, `∞`, and `⊥`. -/
theorem div_self_counterexample_zero : (0 : WheelQ) / 0 ≠ 1 := by decide
theorem div_self_counterexample_inf  : (inf : WheelQ) / inf ≠ 1 := by decide
theorem div_self_counterexample_bot  : (bot : WheelQ) / bot ≠ 1 := by decide

theorem not_forall_div_self : ¬ ∀ a : WheelQ, a / a = 1 := by
  intro h
  exact div_self_counterexample_zero (h 0)

/-! ## Law 1: Numerator Recovery `(a / b) * b = a` -/

/-- Structural factorization `(a / b) * b = a * (b / b)` for all `a, b : WheelQ`. -/
theorem div_mul_eq_mul_div_self (a b : WheelQ) : (a / b) * b = a * (b / b) := by
  simp only [div_eq_mul_inv]
  ac_rfl

/-- **Law 1 (sufficient condition):** if `b` is finite and nonzero, `(a / b) * b = a` for all `a : WheelQ`. -/
theorem div_mul_cancel_of_isFiniteNonzero (a : WheelQ) {b : WheelQ} (hb : b.IsFiniteNonzero) :
    (a / b) * b = a := by
  rw [div_mul_eq_mul_div_self, div_self_of_isFiniteNonzero hb, mul_one]

/-- When `¬ b.IsFiniteNonzero` (`b ∈ {0, ∞, ⊥}`), `(a / b) * b = bot`. -/
theorem div_mul_eq_bot_of_not_isFiniteNonzero (a : WheelQ) {b : WheelQ}
    (hb : ¬ b.IsFiniteNonzero) : (a / b) * b = bot := by
  rw [div_mul_eq_mul_div_self, div_self_eq_bot_of_not_isFiniteNonzero hb, mul_bot]

/-- **Law 1 (exact pointwise domain):** `(a / b) * b = a ↔ b.IsFiniteNonzero ∨ a = bot`. -/
theorem div_mul_cancel_iff (a b : WheelQ) :
    (a / b) * b = a ↔ b.IsFiniteNonzero ∨ a = bot := by
  by_cases hb : b.IsFiniteNonzero
  · simp [hb, div_mul_cancel_of_isFiniteNonzero a hb]
  · simp [hb, div_mul_eq_bot_of_not_isFiniteNonzero a hb, eq_comm]

/-- **Law 1 (exact universal domain in `b`):** `(∀ a, (a / b) * b = a) ↔ b.IsFiniteNonzero`. -/
theorem forall_div_mul_cancel_iff (b : WheelQ) :
    (∀ a : WheelQ, (a / b) * b = a) ↔ b.IsFiniteNonzero := by
  constructor
  · intro h
    have h1 := (div_mul_cancel_iff 1 b).mp (h 1)
    rcases h1 with hb | hbot
    · exact hb
    · cases hbot
  · intro hb a
    exact div_mul_cancel_of_isFiniteNonzero a hb

/-- Counterexamples to unconditional `(a / b) * b = a`: `b = 0` (even for `a = 0`!) and `b = ∞`. -/
theorem div_mul_cancel_counterexample_zero : ((1 : WheelQ) / 0) * 0 ≠ 1 := by wheel_eval
theorem div_mul_cancel_counterexample_zero_num : ((0 : WheelQ) / 0) * 0 ≠ 0 := by wheel_eval
theorem div_mul_cancel_counterexample_inf : ((1 : WheelQ) / inf) * inf ≠ 1 := by wheel_eval

theorem not_forall_div_mul_cancel : ¬ ∀ a b : WheelQ, (a / b) * b = a := by
  intro h
  exact div_mul_cancel_counterexample_zero (h 1 0)

/-! ## Law 2: Common-Factor Cancellation `(a * c) / (b * c) = a / b` -/

/-- Structural factorization `(a * c) / (b * c) = (a / b) * (c / c)`. -/
theorem mul_div_mul_right_eq (a b c : WheelQ) :
    (a * c) / (b * c) = (a / b) * (c / c) := by
  simp only [div_eq_mul_inv, mul_inv]
  ac_rfl

/-- **Law 2 (sufficient condition):** a finite nonzero factor `c` cancels for all `a, b : WheelQ` (including `b = 0`). -/
theorem mul_div_mul_right_of_isFiniteNonzero (a b : WheelQ) {c : WheelQ}
    (hc : c.IsFiniteNonzero) : (a * c) / (b * c) = a / b := by
  rw [mul_div_mul_right_eq, div_self_of_isFiniteNonzero hc, mul_one]

/-- **Law 2 (exact pointwise domain):** `(a * c) / (b * c) = a / b ↔ c.IsFiniteNonzero ∨ a / b = bot`. -/
theorem mul_div_mul_right_iff (a b c : WheelQ) :
    (a * c) / (b * c) = a / b ↔ c.IsFiniteNonzero ∨ a / b = bot := by
  by_cases hc : c.IsFiniteNonzero
  · simp [hc, mul_div_mul_right_of_isFiniteNonzero a b hc]
  · rw [mul_div_mul_right_eq, div_self_eq_bot_of_not_isFiniteNonzero hc, mul_bot]
    simp [hc, eq_comm]

/-- **Law 2 (exact universal domain in `c`):** `(∀ a b, (a * c) / (b * c) = a / b) ↔ c.IsFiniteNonzero`. -/
theorem forall_mul_div_mul_right_iff (c : WheelQ) :
    (∀ a b : WheelQ, (a * c) / (b * c) = a / b) ↔ c.IsFiniteNonzero := by
  constructor
  · intro h
    have h1 := (mul_div_mul_right_iff 1 1 c).mp (h 1 1)
    rcases h1 with hc | hbot
    · exact hc
    · exfalso
      revert hbot
      wheel_eval
  · intro hc a b
    exact mul_div_mul_right_of_isFiniteNonzero a b hc

/-- Counterexamples to unconditional cancellation at `c = 0` and `c = ∞`. -/
theorem mul_div_mul_counterexample_zero :
    ((1 : WheelQ) * 0) / (2 * 0) ≠ (1 : WheelQ) / 2 := by wheel_eval

theorem mul_div_mul_counterexample_inf :
    ((1 : WheelQ) * inf) / (2 * inf) ≠ (1 : WheelQ) / 2 := by wheel_eval

theorem not_forall_mul_div_mul_right :
    ¬ ∀ a b c : WheelQ, (a * c) / (b * c) = a / b := by
  intro h
  exact mul_div_mul_counterexample_zero (h 1 2 0)

/-! ## Law 3: Multiplicative Cancellation `a * c = b * c → a = b` -/

/-- **Law 3 (sufficient condition):** if `c` is finite and nonzero, `a * c = b * c → a = b`. -/
theorem mul_right_cancel_of_isFiniteNonzero {a b c : WheelQ}
    (hc : c.IsFiniteNonzero) (h : a * c = b * c) : a = b := by
  have hdiv : (a * c) / c = (b * c) / c := congrArg (· / c) h
  have key : ∀ x : WheelQ, (x * c) / c = x := fun x => by
    calc
      (x * c) / c = x * (c / c) := by simp only [div_eq_mul_inv]; ac_rfl
      _ = x := by rw [div_self_of_isFiniteNonzero hc, mul_one]
  rwa [key a, key b] at hdiv

/-- **Law 3 (exact universal domain in `c`):** `(∀ a b, a * c = b * c → a = b) ↔ c.IsFiniteNonzero`. -/
theorem forall_mul_right_cancel_iff (c : WheelQ) :
    (∀ a b : WheelQ, a * c = b * c → a = b) ↔ c.IsFiniteNonzero := by
  constructor
  · intro h
    cases c with
    | fin q =>
      simp only [isFiniteNonzero_fin]
      intro hq
      subst hq
      have h12 : (1 : WheelQ) = 2 := h 1 2 (by wheel_eval)
      revert h12; wheel_eval
    | inf =>
      have h12 : (1 : WheelQ) = 2 := h 1 2 (by wheel_eval)
      revert h12; wheel_eval
    | bot =>
      have h12 : (1 : WheelQ) = 2 := h 1 2 (by wheel_eval)
      revert h12; wheel_eval
  · intro hc a b hab
    exact mul_right_cancel_of_isFiniteNonzero hc hab

/-- Counterexamples to multiplicative cancellation at `c = 0`, `c = ∞`, and `c = ⊥`. -/
theorem mul_cancel_counterexample_zero :
    (1 : WheelQ) * 0 = 2 * 0 ∧ (1 : WheelQ) ≠ 2 := by wheel_eval

theorem mul_cancel_counterexample_inf :
    (1 : WheelQ) * inf = 2 * inf ∧ (1 : WheelQ) ≠ 2 := by wheel_eval

theorem mul_cancel_counterexample_bot :
    (1 : WheelQ) * bot = 2 * bot ∧ (1 : WheelQ) ≠ 2 := by wheel_eval

theorem not_forall_mul_right_cancel :
    ¬ ∀ a b c : WheelQ, a * c = b * c → a = b := by
  intro h
  exact mul_cancel_counterexample_zero.2 (h 1 2 0 mul_cancel_counterexample_zero.1)

/-! ## Law 5: Common-Denominator Addition `a / b + c / d = (a * d + b * c) / (b * d)` -/

/-- **Law 5, Regime A (all four operands finite, EVEN when `b = 0` or `d = 0`!):**
    for arbitrary finite rationals `a, b, c, d` (including zero denominators),
    cross-multiplication addition holds identically. -/
theorem div_add_div_of_isFinite {a b c d : WheelQ}
    (ha : a.IsFinite) (hb : b.IsFinite) (hc : c.IsFinite) (hd : d.IsFinite) :
    a / b + c / d = (a * d + b * c) / (b * d) := by
  rcases (isFinite_iff_exists a).mp ha with ⟨p, rfl⟩
  rcases (isFinite_iff_exists b).mp hb with ⟨q, rfl⟩
  rcases (isFinite_iff_exists c).mp hc with ⟨r, rfl⟩
  rcases (isFinite_iff_exists d).mp hd with ⟨s, rfl⟩
  by_cases hq : q = 0 <;> by_cases hs : s = 0
  · subst hq hs
    by_cases hp : p = 0 <;> by_cases hr : r = 0
    · subst hp hr; norm_num [div_eq_mul_inv, fin_mul_inf, inv_fin]
    · subst hp; simp [div_zero_of_ne_zero hr]
    · subst hr; simp [div_zero_of_ne_zero hp]
    · simp [div_zero_of_ne_zero hp, div_zero_of_ne_zero hr]
  · subst hq
    by_cases hp : p = 0
    · subst hp; simp [hs]
    · have hps : p * s ≠ 0 := mul_ne_zero hp hs
      simp [div_zero_of_ne_zero hp, fin_div_fin_of_ne_zero r hs, div_zero_of_ne_zero hps]
  · subst hs
    by_cases hr : r = 0
    · subst hr; simp [hq]
    · have hqr : q * r ≠ 0 := mul_ne_zero hq hr
      simp [fin_div_fin_of_ne_zero p hq, div_zero_of_ne_zero hr, div_zero_of_ne_zero hqr]
  · have hqs : q * s ≠ 0 := mul_ne_zero hq hs
    simp [fin_div_fin_of_ne_zero p hq, fin_div_fin_of_ne_zero r hs,
      fin_div_fin_of_ne_zero (p * s + q * r) hqs, div_add_div p r hq hs]

/-- **Law 5, Regime B (arbitrary numerators `a, c : WheelQ`, finite nonzero denominators `b, d`):**
    holds even when `a, c ∈ {∞, ⊥}`. -/
theorem div_add_div_of_denom_isFiniteNonzero (a : WheelQ) {b : WheelQ} (c : WheelQ) {d : WheelQ}
    (hb : b.IsFiniteNonzero) (hd : d.IsFiniteNonzero) :
    a / b + c / d = (a * d + b * c) / (b * d) := by
  rcases (isFiniteNonzero_iff_exists b).mp hb with ⟨q, hq, rfl⟩
  rcases (isFiniteNonzero_iff_exists d).mp hd with ⟨s, hs, rfl⟩
  have hqs : q * s ≠ 0 := mul_ne_zero hq hs
  have hqi : q⁻¹ ≠ 0 := inv_ne_zero hq
  have hsi : s⁻¹ ≠ 0 := inv_ne_zero hs
  cases a with
  | fin p =>
    cases c with
    | fin r =>
      exact div_add_div_of_isFinite trivial trivial trivial trivial
    | inf =>
      simp [div_eq_mul_inv, hq, hs, hqs, hsi]
    | bot => simp
  | inf =>
    cases c with
    | fin r =>
      simp [div_eq_mul_inv, hq, hs, hqs, hqi]
    | inf =>
      simp [div_eq_mul_inv, hq, hs, hqs, hqi, hsi]
    | bot => simp
  | bot => simp

/-- Counterexample 1 to unconditional Law 5 (`b = ∞`): `1 / ∞ + 1 / 1 = 1 ≠ ⊥`. -/
theorem div_add_div_counterexample_inf_denom :
    (1 : WheelQ) / inf + 1 / 1 ≠ ((1 : WheelQ) * 1 + inf * 1) / (inf * 1) := by wheel_eval

/-- Counterexample 2 to unconditional Law 5 (`a = 1, b = 0, c = 1, d = ∞`): `∞ ≠ ⊥`. -/
theorem div_add_div_counterexample_zero_and_inf :
    (1 : WheelQ) / 0 + 1 / inf ≠ ((1 : WheelQ) * inf + 0 * 1) / (0 * inf) := by wheel_eval

theorem not_forall_div_add_div :
    ¬ ∀ a b c d : WheelQ, a / b + c / d = (a * d + b * c) / (b * d) := by
  intro h
  exact div_add_div_counterexample_inf_denom (h 1 inf 1 1)

/-! ## Law 7: Distributivity `(a + b) * c = a * c + b * c` and Carlström's Wheel Identities -/

/-- **Law 7 (sufficient condition):** right distributivity `(a + b) * c = a * c + b * c`
    holds for all `a, b : WheelQ` whenever `c ≠ inf` (including `c = 0` and `c = bot`). -/
theorem add_mul_of_ne_inf (a b : WheelQ) {c : WheelQ} (hc : c ≠ inf) :
    (a + b) * c = a * c + b * c := by
  cases c with
  | fin s =>
    by_cases hs : s = 0
    · subst hs
      cases a <;> cases b <;> simp
    · cases a <;> cases b <;> simp [hs, _root_.add_mul]
  | inf => exact False.elim (hc rfl)
  | bot => simp

/-- Right distributivity for any finite multiplier `c.IsFinite`. -/
theorem add_mul_of_isFinite (a b : WheelQ) {c : WheelQ} (hc : c.IsFinite) :
    (a + b) * c = a * c + b * c := by
  apply add_mul_of_ne_inf
  rintro rfl
  exact hc

/-- Left distributivity `c * (a + b) = c * a + c * b` whenever `c ≠ inf`. -/
theorem mul_add_of_ne_inf {c : WheelQ} (hc : c ≠ inf) (a b : WheelQ) :
    c * (a + b) = c * a + c * b := by
  simp only [mul_comm c]
  exact add_mul_of_ne_inf a b hc

/-- **Law 7 (exact universal domain in `c`):** `(∀ a b, (a + b) * c = a * c + b * c) ↔ c ≠ inf`. -/
theorem forall_add_mul_iff (c : WheelQ) :
    (∀ a b : WheelQ, (a + b) * c = a * c + b * c) ↔ c ≠ inf := by
  constructor
  · rintro h rfl
    have h11 : ((1 : WheelQ) + 1) * inf = 1 * inf + 1 * inf := h 1 1
    revert h11; wheel_eval
  · intro hc a b
    exact add_mul_of_ne_inf a b hc

/-- Counterexamples to unconditional distributivity at `c = ∞`. -/
theorem add_mul_counterexample_inf :
    ((1 : WheelQ) + 1) * inf ≠ (1 : WheelQ) * inf + 1 * inf := by wheel_eval

theorem add_mul_counterexample_zero_inf :
    ((1 : WheelQ) + 0) * inf ≠ (1 : WheelQ) * inf + 0 * inf := by wheel_eval

theorem not_forall_add_mul :
    ¬ ∀ a b c : WheelQ, (a + b) * c = a * c + b * c := by
  intro h
  exact add_mul_counterexample_inf (h 1 1 inf)

/-- **Carlström's unconditional wheel distributivity identity:**
    `(a + b) * c + 0 * c = a * c + b * c` holds everywhere on `WheelQ`. -/
theorem wheel_add_mul (a b c : WheelQ) :
    (a + b) * c + 0 * c = a * c + b * c := by
  cases c with
  | fin s =>
    rw [add_mul_of_ne_inf a b (fin_ne_inf s)]
    have h0 : (0 : WheelQ) * fin s = 0 := by
      change fin (0 * s) = fin 0
      simp
    rw [h0, add_zero]
  | inf =>
    have h0 : (0 : WheelQ) * inf = bot := rfl
    rw [h0, add_bot]
    have h_sorb : ∀ x : WheelQ, x * inf = inf ∨ x * inf = bot := by
      intro x
      cases x with
      | fin q => by_cases hq : q = 0 <;> simp [fin_mul_inf, hq]
      | inf => left; rfl
      | bot => right; rfl
    rcases h_sorb a with ha | ha <;> rcases h_sorb b with hb | hb <;> simp [ha, hb]
  | bot => simp

/-- **Carlström's unconditional wheel division-of-sums identity:**
    `(x + y * z) / y = x / y + z + 0 * y` for all `x, y, z : WheelQ`. -/
theorem wheel_add_mul_div (x y z : WheelQ) :
    (x + y * z) / y = x / y + z + 0 * y := by
  cases y with
  | fin q =>
    by_cases hq : q = 0
    · subst hq
      have h00 : (0 : WheelQ) * fin 0 = 0 := by change fin (0 * 0) = fin 0; simp
      cases z with
      | fin s =>
        have h0s : fin 0 * fin s = (0 : WheelQ) := by change fin (0 * s) = fin 0; simp
        rw [h0s, add_zero, h00, add_zero]
        cases x with
        | fin p =>
          by_cases hp : p = 0
          · subst hp; simp
          · simp [div_zero_of_ne_zero hp]
        | inf => simp
        | bot => simp
      | inf =>
        rw [h00, add_zero]
        cases x with
        | fin p =>
          by_cases hp : p = 0
          · subst hp; simp
          · simp [div_zero_of_ne_zero hp]
        | inf => simp
        | bot => simp
      | bot => simp
    · have h0q : (0 : WheelQ) * fin q = 0 := by change fin (0 * q) = fin 0; simp
      rw [h0q, add_zero]
      simp only [div_eq_mul_inv, inv_fin_of_ne_zero hq]
      rw [add_mul_of_ne_inf x (fin q * z) (fin_ne_inf q⁻¹)]
      rw [mul_comm (fin q) z, mul_assoc z (fin q) (fin q⁻¹)]
      have hqq : fin q * fin q⁻¹ = (1 : WheelQ) := by
        change fin (q * q⁻¹) = fin 1
        rw [mul_inv_cancel₀ hq]
      rw [hqq, mul_one]
  | inf =>
    have h0 : (0 : WheelQ) * inf = bot := rfl
    rw [h0, add_bot]
    cases z with
    | fin s =>
      by_cases hs : s = 0
      · subst hs; simp [div_eq_mul_inv]
      · simp [div_eq_mul_inv, hs]
        cases x <;> rfl
    | inf =>
      cases x <;> rfl
    | bot => simp
  | bot => simp

/-! ## Law 9: Multiplication by Zero and Division-by-Zero Trichotomy -/

/-- **Law 9 (exact zero-annihilation domain):** `0 * a = 0 ↔ a.IsFinite`. -/
theorem zero_mul_eq_zero_iff (a : WheelQ) : 0 * a = 0 ↔ a.IsFinite := by
  cases a <;> simp

theorem mul_zero_eq_zero_iff (a : WheelQ) : a * 0 = 0 ↔ a.IsFinite := by
  rw [mul_comm]
  exact zero_mul_eq_zero_iff a

/-- On special values (`∞` and `⊥`), multiplication by zero yields `bot`. -/
theorem zero_mul_eq_bot_iff (a : WheelQ) : 0 * a = bot ↔ a.IsSpecial := by
  cases a <;> simp [IsSpecial]

theorem zero_mul_inf_eq_bot : (0 : WheelQ) * inf = bot := rfl
theorem zero_mul_bot_eq_bot : (0 : WheelQ) * bot = bot := rfl

theorem zero_mul_counterexample_inf : (0 : WheelQ) * inf ≠ 0 := by decide
theorem zero_mul_counterexample_bot : (0 : WheelQ) * bot ≠ 0 := by decide

theorem not_forall_zero_mul : ¬ ∀ a : WheelQ, 0 * a = 0 := by
  intro h
  exact zero_mul_counterexample_inf (h inf)

/-- Unary negation equals `(-1) * a` unconditionally across `WheelQ`. -/
theorem neg_eq_neg_one_mul (a : WheelQ) : -a = (-1 : WheelQ) * a := by
  cases a with
  | fin q => change fin (-q) = fin (-1 * q); ring_nf
  | inf =>
    have h1 : (-1 : WheelQ) = fin (-1) := rfl
    rw [h1, fin_mul_inf_of_ne_zero (by norm_num), neg_inf]
  | bot => rfl

/-- Self-subtraction vanishes (`a - a = 0`) if and only if `a` is finite. -/
theorem sub_self_eq_zero_iff (a : WheelQ) : a - a = 0 ↔ a.IsFinite := by
  cases a with
  | fin q => simp
  | inf => decide
  | bot => decide

/-- Complete trichotomy for `a / 0` over `WheelQ`. -/
theorem div_zero_cases (a : WheelQ) :
    (a = 0 ∧ a / 0 = bot) ∨
    (a = bot ∧ a / 0 = bot) ∨
    (a ≠ 0 ∧ a ≠ bot ∧ a / 0 = inf) := by
  cases a with
  | fin q =>
    by_cases hq : q = 0
    · subst hq; left; exact ⟨rfl, rfl⟩
    · right; right
      refine ⟨?_, fin_ne_bot q, div_zero_of_ne_zero hq⟩
      intro h
      exact hq (fin_inj.mp h)
  | inf =>
    right; right
    exact ⟨inf_ne_fin 0, inf_ne_bot, rfl⟩
  | bot =>
    right; left
    exact ⟨rfl, rfl⟩

end WheelQ
end ZeroDiv
