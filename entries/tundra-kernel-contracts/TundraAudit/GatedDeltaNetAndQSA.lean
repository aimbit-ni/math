-- SPDX-License-Identifier: MIT
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Gated DeltaNet in exact real arithmetic

The CUDA state has 128 rows per head. Fixing an output column gives the vector
recurrence below, with the shared write vector f = (β * v) • k. The disturbance
is the total local error measured against the real update at the perturbed input.
-/

namespace TundraAudit.GDN

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The key `y`, scaled by `1 / √(‖y‖ ^ 2 + ε)`. If the root is zero, the result is `0` by Mathlib's convention; this cannot happen
for `ε > 0`. -/
def convKey (ε : ℝ) (y : H) := (1 / Real.sqrt (‖y‖ ^ 2 + ε)) • y

theorem convKey_energy (y : H) (ε : ℝ) (hε : 0 < ε) :
    ‖convKey ε y‖ ^ 2 = ‖y‖ ^ 2 / (‖y‖ ^ 2 + ε) := by
  simp (disch := positivity) [convKey, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt]; ring

theorem convKey_strict (y : H) (ε : ℝ) (hε : 0 < ε) :
    ‖convKey ε y‖ ^ 2 < 1 := by
  rw [convKey_energy y ε hε, div_lt_one (by positivity)]
  exact lt_add_of_pos_right _ hε

theorem convKey_zero (ε : ℝ) (hε : 0 < ε) :
    0 < Real.sqrt (‖(0 : H)‖ ^ 2 + ε) ∧ convKey ε (0 : H) = 0 := by
      refine ⟨?_, ?_⟩
      · exact Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg (ε - 1), sq_nonneg (ε + 1)])
      · simp (disch := positivity) [TundraAudit.GDN.convKey]

theorem delta_energy (β : ℝ) (k u : H) :
    ‖u - (β * inner ℝ k u) • k‖ ^ 2 =
      ‖u‖ ^ 2 - β * (2 - β) * inner ℝ k u ^ 2 +
        β ^ 2 * (‖k‖ ^ 2 - 1) * inner ℝ k u ^ 2 := by
          have e : ‖u - (β * Inner.inner ℝ k u) • k‖ ^ 2 = ‖u‖ ^ 2 - β * (2 - β * ‖k‖ ^ 2) * Inner.inner ℝ k u
            ^ 2 := by
            have c : inner ℝ u k = Inner.inner ℝ k u := (by
              first | rfl | exact real_inner_comm _ _);
              rw [show u - (β * Inner.inner ℝ k u) • k = u - (β * Inner.inner ℝ k u) • k by
              module, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
                c];
              ring1
          linear_combination e

theorem delta_nonexpansive {β : ℝ} {k : H} (hk : ‖k‖ ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ 2) (u : H) :
    ‖u - (β * inner ℝ k u) • k‖ ≤ ‖u‖ := by
      have e : ‖u - (β * Inner.inner ℝ k u) • k‖ ^ 2 = ‖u‖ ^ 2 - β * (2 - β * ‖k‖ ^ 2) * Inner.inner ℝ k u ^ 2
        := by
        have c : inner ℝ u k = Inner.inner ℝ k u := (by
          exact real_inner_comm _ _);
          rw [show u - (β * Inner.inner ℝ k u) • k = u - (β * Inner.inner ℝ k u) • k by
          module, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, c];
          ring1
      have b : 0 ≤ β := by assumption
      have q : 0 ≤ β * (2 - β * ‖k‖ ^ 2) := mul_nonneg b (by
          (have q : ‖k‖ ^ 2 ≤ 1 := (by
              nlinarith [norm_nonneg k]);
              nlinarith [mul_le_mul_of_nonneg_left q b]))
      have s := e.le.trans (sub_le_self _ (mul_nonneg q (sq_nonneg (Inner.inner ℝ k u))))
      have n : ‖u - (β * Inner.inner ℝ k u) • k‖ ≤ ‖u‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 s
      exact n

theorem gated_step {g β δ : ℝ} {k u w a b : H} (hg : 0 ≤ g) (hk : ‖k‖ ≤ 1)
    (hb : 0 ≤ β) (hb' : β ≤ 2) (hab : ‖a - b‖ ≤ δ) :
    ‖(g • (u - (β * inner ℝ k u) • k) + a) -
      (g • (w - (β * inner ℝ k w) • k) + b)‖ ≤ g * ‖u - w‖ + δ := by
        rename_i inst inst_1
        have aux_h : ∀ (w k : H) (c : ℝ), 0 ≤ c → c * ‖k‖ ^ 2 ≤ 2 → ‖w - (c * inner ℝ k w) • k‖ ≤ ‖w‖ := fun w
          k c h0 h2 => le_of_sq_le_sq (by
            (rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
                real_inner_comm k w];
                linarith only [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h2)) (sq_nonneg (inner ℝ k w))]))
          (norm_nonneg w)
        have aux_f : ‖g • (u - (β * Inner.inner ℝ k u) • k) + a - (g • (w - (β * Inner.inner ℝ k w) • k) + b)‖
          ≤ g * ‖u - w‖ + δ := (congrArg norm (show g • (u - (β * Inner.inner ℝ k u) • k) + a - (g • (w - (β *
              Inner.inner ℝ k w) • k) + b) = g • (u - w - (β * inner ℝ k (u - w)) • k) + (a - b) from by
              (rw [inner_sub_right];
                  module))).trans_le ((norm_add_le _ _).trans (add_le_add (show ‖g • (u - w - (β * inner ℝ k (u
                - w)) • k)‖ ≤ g * ‖u - w‖ from by
                (rw [norm_smul, Real.norm_of_nonneg hg];
                      exact mul_le_mul_of_nonneg_left (aux_h (u - w) k β hb ((mul_le_of_le_one_right hb
                        (pow_le_one₀ (norm_nonneg _) hk)).trans hb')) hg)) hab))
        linarith only [aux_f]

theorem column_contraction {g β : ℝ} {k : H} (u w : H) (v : ℝ)
    (hg : 0 ≤ g) (hg' : g < 1) (hk : ‖k‖ ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ 2) (hne : u ≠ w) :
    ‖(g • (u - (β * inner ℝ k u) • k) + (β * v) • k) -
      (g • (w - (β * inner ℝ k w) • k) + (β * v) • k)‖ < ‖u - w‖ := by
  refine lt_of_le_of_lt (b := g * ‖u - w‖ + 0) ?_ ?_ <;> [(apply gated_step <;> first | assumption | simp);
    (simp only [add_zero];
      apply mul_lt_of_lt_one_left <;> simp_all [norm_pos_iff, sub_ne_zero])]

/-- The softplus branch used in gdn_ab_kernel, including the cutoff at twenty. -/
def softplus (v : ℝ) := if 20 < v then v else Real.log (1 + Real.exp v)

theorem softplus_pos (v : ℝ) : 0 < softplus v := by
  unfold softplus
  split_ifs <;> first | linarith | apply Real.log_pos; simpa using Real.exp_pos _

theorem sigmoid_range (x : ℝ) : 0 < 1 / (1 + Real.exp (-x)) ∧ 1 / (1 + Real.exp (-x)) < 1 := by
  exact ⟨by
      (have goal' : (0 : ℝ) < ((1 : ℝ) + Real.exp (-x))⁻¹ := (by
          linarith only [show (0 : ℝ) < ((1 : ℝ) + Real.exp (-x))⁻¹ by
            positivity]);
          exact lt_of_eq_of_lt (by
          ring1) (lt_of_lt_of_eq goal' (by
            ring1))), by
      (have key0 : ((1 : ℝ) + Real.exp (-x))⁻¹ + Real.exp (-x) * ((1 : ℝ) + Real.exp (-x))⁻¹ ≤ (1 : ℝ) :=
          le_of_eq_of_le (by
          ring1) (le_of_le_of_eq (le_of_eq (mul_inv_cancel₀ (ne_of_gt (show 0 < (1 : ℝ) + Real.exp (-x) by
                  positivity)))) (by
            ring1));
          have goal' : ((1 : ℝ) + Real.exp (-x))⁻¹ < (1 : ℝ) := (by
          linarith only [key0, show (0 : ℝ) < ((1 : ℝ) + Real.exp (-x))⁻¹ by
            positivity, show (0 : ℝ) < Real.exp (-x) * ((1 : ℝ) + Real.exp (-x))⁻¹ by
            positivity]);
          exact lt_of_eq_of_lt (by
          ring1) (lt_of_lt_of_eq goal' (by
            ring1)))⟩

theorem gate_range (v a : ℝ) (ha : a < 0) :
    softplus v * a < 0 ∧ 0 < Real.exp (softplus v * a) ∧ Real.exp (softplus v * a) < 1 := by
      refine ⟨?_, ?_⟩
      · exact mul_neg_of_pos_of_neg (softplus_pos v) ha
      · refine ⟨?_, ?_⟩
        · positivity
        · simp only [Real.exp_lt_one_iff]; (apply mul_neg_of_pos_of_neg <;> first | assumption | apply
          softplus_pos)

theorem nonnegative_gate (v a : ℝ) (ha : 0 ≤ a) : 1 ≤ Real.exp (softplus v * a) := by
  simp only [Real.one_le_exp_iff]; (apply mul_nonneg <;> first | assumption | exact (softplus_pos _).le)

/-- With key zero and unit error at each step, the zero log gate admits linear drift. -/
theorem linear_drift (v : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) = Real.exp (softplus v * 0) * (n : ℝ) + 1 := by norm_num

/-- At gain two the same unit disturbance produces 2^n - 1, starting at zero. -/
theorem exponential_drift (n : ℕ) :
    (2 : ℝ) ^ (n + 1) - 1 = Real.exp (Real.log 2) * (2 ^ n - 1) + 1 := by
  simp (disch := positivity) [Real.exp_log]; ring

theorem gain_two : Real.exp (softplus 0 * 1) = 2 := by norm_num [softplus]; (rw [Real.exp_log]; norm_num)

open Filter

theorem unit_error_diverges :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n + (-1)) atTop atTop := by
      refine ⟨?_, ?_⟩
      · exact _root_.tendsto_natCast_atTop_atTop
      · apply tendsto_atTop_add_const_right; apply tendsto_pow_atTop_atTop_of_one_lt; norm_num

section Horizon

variable {N : ℕ} {s t f e k : ℕ → H} {β : ℕ → ℝ} {g δ : ℝ}

/-- The gate bound is uniform across the window. Keys and writes may change at every step. -/
theorem quantized_drift (hg : 0 ≤ g) (hg' : g < 1) (hd : 0 ≤ δ)
    (hk : ∀ n < N, ‖k n‖ ≤ 1) (hb : ∀ n < N, 0 ≤ β n) (hb' : ∀ n < N, β n ≤ 2)
    (hs : ∀ n < N, s (n + 1) = g • (s n - (β n * inner ℝ (k n) (s n)) • k n) + f n)
    (ht : ∀ n < N, t (n + 1) = g • (t n - (β n * inner ℝ (k n) (t n)) • k n) + f n + e n)
    (he : ∀ n < N, ‖e n‖ ≤ δ) :
    ‖s N - t N‖ ≤ g ^ N * ‖s 0 - t 0‖ + δ / (1 - g) * (1 - g ^ N) ∧
      (s 0 = t 0 → ‖s N - t N‖ ≤ δ / (1 - g)) := by
        rename_i inst inst_1
        exact ⟨by
            (have aux_h : ∀ (w k : H) (c : ℝ), 0 ≤ c → c * ‖k‖ ^ 2 ≤ 2 → ‖w - (c * inner ℝ k w) • k‖ ≤ ‖w‖ :=
                fun w k c h0 h2 => le_of_sq_le_sq (by
                (rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
                      real_inner_comm k w];
                      linarith only [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h2)) (sq_nonneg (inner ℝ k w))]))
                (norm_nonneg w);
                have aux_g : ∀ (D : ℕ → ℝ) (q d r : ℝ) (m : ℕ), r = 1 - q → 0 ≤ q → q < 1 → (∀ n, n < m → D (n
                  + 1) ≤ q * D n + d) → D m ≤ q ^ m * D 0 + d * r⁻¹ * (1 - q ^ m) := (by
                (intro D q d r m hr h0 h1 hs;
                      have hq : r * r⁻¹ = 1 := mul_inv_cancel₀ (hr.trans_ne (sub_pos.2 h1).ne');
                    induction m with
                    | zero => simp
                    | succ m ih =>
                      (have i := mul_le_mul_of_nonneg_left (ih
                        fun n hn => hs n (Nat.lt_succ_of_lt hn)) h0;
                          have s := hs m (Nat.lt_succ_self m);
                          rw [hr] at hq i ⊢;
                          rw [pow_succ];
                          linear_combination i + s - d * hq)));
                have aux_f : ‖s N - t N‖ ≤ g ^ N * ‖s 0 - t 0‖ + δ * ((1 : ℝ) - g)⁻¹ * (1 - g ^ N) := aux_g
                (fun n => ‖s n - t n‖) g δ ((1 : ℝ) - g) N (show (1 : ℝ) - g = 1 - g from by
                rfl) hg hg' fun n aux_n => (congrArg norm (show s (n + 1) - t (n + 1) = g • (s n - t n - (β n *
                    inner ℝ (k n) (s n - t n)) • k n) + -e n from by
                  (rw [hs n aux_n, ht n aux_n, inner_sub_right];
                        module))).trans_le ((norm_add_le _ _).trans (add_le_add (show ‖g • (s n - t n - (β n *
                    inner ℝ (k n) (s n - t n)) • k n)‖ ≤ g * ‖s n - t n‖ from by
                    (rw [norm_smul, Real.norm_of_nonneg hg];
                            exact mul_le_mul_of_nonneg_left (aux_h (s n - t n) (k n) (β n) (hb n aux_n)
                            ((mul_le_of_le_one_right (hb n aux_n) (pow_le_one₀ (norm_nonneg _) (hk n
                            aux_n))).trans (hb' n aux_n))) hg)) ((norm_neg _).trans_le (he n aux_n))));
                simp only [div_eq_mul_inv δ ((1 : ℝ) - g)];
                linarith only [aux_f, mul_le_of_le_one_left (norm_nonneg _ : (0 : ℝ) ≤ ‖(s 0) - (t 0)‖)
                (pow_le_one₀ (n := N) hg hg'.le), mul_nonneg (mul_nonneg hd (inv_nonneg.2 ((show ((1 : ℝ) - g)
                    = 1 - g from by
                        rfl).trans_ge (sub_nonneg.2 hg'.le)))) (pow_nonneg hg N)]), by
            (intro h;
                have aux_h : ∀ (w k : H) (c : ℝ), 0 ≤ c → c * ‖k‖ ^ 2 ≤ 2 → ‖w - (c * inner ℝ k w) • k‖ ≤ ‖w‖
                := (fun w k c h0 h2 => le_of_sq_le_sq (by
                  (rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
                          real_inner_comm k w];
                        linarith only [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h2)) (sq_nonneg (inner ℝ k
                          w))])) (norm_nonneg w));
                have aux_g : ∀ (D : ℕ → ℝ) (q d r : ℝ) (m : ℕ), r = 1 - q → 0 ≤ q → q < 1 → (∀ n, n < m → D (n
                  + 1) ≤ q * D n + d) → D m ≤ q ^ m * D 0 + d * r⁻¹ * (1 - q ^ m) := (by
                (intro D q d r m hr h0 h1 hs;
                      have hq : r * r⁻¹ = 1 := mul_inv_cancel₀ (hr.trans_ne (sub_pos.2 h1).ne');
                    induction m with
                    | zero => simp
                    | succ m ih =>
                      (have i := mul_le_mul_of_nonneg_left (ih
                        fun n hn => hs n (Nat.lt_succ_of_lt hn)) h0;
                          have s := hs m (Nat.lt_succ_self m);
                          rw [hr] at hq i ⊢;
                          rw [pow_succ];
                          linear_combination i + s - d * hq)));
                have aux_f : ‖(s N) - (t N)‖ ≤ g ^ N * ‖(s 0) - (t 0)‖ + (δ) * ((1 : ℝ) - g)⁻¹ * (1 - g ^ N) :=
                aux_g (fun n => ‖(s n) - (t n)‖) g (δ) ((1 : ℝ) - g) N (show ((1 : ℝ) - g) = 1 - g from by
                rfl) hg hg' (fun n aux_n => ((congrArg norm (show (s (n + 1)) - (t (n + 1)) = g • (((s n) - (t
                    n)) - (((β n)) * inner ℝ (k n) ((s n) - (t n))) • (k n)) + (-(e n)) from by
                      (rw [(hs n aux_n), (ht n aux_n), inner_sub_right];
                              module))).trans_le ((norm_add_le _ _).trans (add_le_add (show ‖g • (((s n) - (t
                    n)) - (((β n)) * inner ℝ (k n) ((s n) - (t n))) • (k n))‖ ≤ g * ‖(s n) - (t n)‖ from by
                        (rw [norm_smul, Real.norm_of_nonneg hg];
                                exact mul_le_mul_of_nonneg_left (aux_h ((s n) - (t n)) (k n) ((β n)) (hb n
                                aux_n) ((mul_le_of_le_one_right (hb n aux_n) (pow_le_one₀ (norm_nonneg _) (hk n
                                aux_n))).trans (hb' n aux_n))) hg)) ((norm_neg _).trans_le (he n aux_n))))));
                have aux_z : ‖(s 0) - (t 0)‖ = 0 := (by
                rw [h, sub_self, norm_zero]);
                simp only [div_eq_mul_inv δ ((1 : ℝ) - g)];
                linarith only [aux_f, mul_le_of_le_one_left (norm_nonneg _ : (0 : ℝ) ≤ ‖(s 0) - (t 0)‖)
                (pow_le_one₀ (n := N) hg hg'.le), mul_nonneg (mul_nonneg hd (inv_nonneg.2 ((show ((1 : ℝ) - g)
                    = 1 - g from by
                        rfl).trans_ge (sub_nonneg.2 hg'.le)))) (pow_nonneg hg N), mul_le_mul_of_nonneg_left
                aux_z.le (pow_nonneg hg N)])⟩

omit [InnerProductSpace ℝ H] in
theorem horizon_ceiling (hg : 0 ≤ g) (hg' : g < 1) (hd : 0 ≤ δ) (u w : H) (n : ℕ) :
    g ^ n * ‖u - w‖ + δ / (1 - g) * (1 - g ^ n) ≤ ‖u - w‖ + δ / (1 - g) := by

      have key0 : g ^ n * ‖u - w‖ ≤ ‖u - w‖ := le_of_eq_of_le (by
          ring1) (le_of_le_of_eq (mul_le_mul_of_nonneg_left (show g ^ n ≤ 1 by
              exact pow_le_one₀ (by
                positivity) (by
                linarith)) (show 0 ≤ ‖u - w‖ by
              positivity)) (by
            ring1))
      have goal' : g ^ n * ‖u - w‖ + δ * ((1 : ℝ) - g)⁻¹ + (-1 : ℝ) * g ^ n * δ * ((1 : ℝ) - g)⁻¹ ≤ ‖u - w‖ + δ
        * ((1 : ℝ) - g)⁻¹ := by
        linarith only [key0, show (0 : ℝ) ≤ g ^ n * ‖u - w‖ by
          positivity, show (0 : ℝ) ≤ δ * ((1 : ℝ) - g)⁻¹ by
          positivity, show (0 : ℝ) ≤ g ^ n * δ * ((1 : ℝ) - g)⁻¹ by
          positivity, show (0 : ℝ) ≤ ‖u - w‖ by
          positivity]
      exact le_of_eq_of_le (by ring1) (le_of_le_of_eq goal' (by ring1))

end Horizon
end
end TundraAudit.GDN

namespace TundraAudit.Window

/-! The register state Ω contains the recurrent matrix and three convolution taps.
The readout may depend on the current token, so the scan remembers its latest output.
The argument c is Metal's decoded commit_at, zero for verify and W for full commit. -/

variable {Ω X Y : Type*} (step : Ω × Y → X → Ω × Y) (initial : Ω × Y) (xs : List X)

def run (c : ℕ) : Ω × List Y :=
  (((xs.scanl step initial)[c]?.getD initial).1, (xs.scanl step initial).tail.map Prod.snd)

attribute [local simp] run List.getElem?_scanl List.getElem?_tail

/-- Verify reads the m-th emitted value from exactly the m-step sequential fold. -/
theorem verify_prefix (m : ℕ) (hm : m + 1 ≤ xs.length) :
    (run step initial xs 0).1 = initial.1 ∧
    (run step initial xs 0).2[m]? = some (((xs.take (m + 1)).foldl step initial).2) := by
      refine ⟨?_, ?_⟩
      · norm_num at *
      · induction xs generalizing m <;> simp_all [TundraAudit.Window.run]

/-- Decoded partial commits keep the full output stream, including rejected tokens. -/
theorem partial_commit (c : ℕ) :
    (c ≤ xs.length → (run step initial xs c).1 = ((xs.take c).foldl step initial).1) ∧
    (run step initial xs c).2 = (run step initial xs 0).2 := by
      refine ⟨?_, ?_⟩
      · intro hc
        induction c generalizing xs <;> simp_all
      · rfl

theorem full_commit :
    (run step initial xs xs.length).1 = (xs.foldl step initial).1 ∧
    (run step initial xs xs.length).2 = (run step initial xs 0).2 := by
      refine ⟨?_, ?_⟩
      · norm_num
      · rfl

attribute [local grind] run

/-- No iteration reaches an out-of-range commit index. -/
theorem missed_commit (c : ℕ) (hc : xs.length < c) :
    run step initial xs c = run step initial xs 0 := by refine Prod.ext ?_ ?_ <;> [grind; rfl]

end TundraAudit.Window

namespace TundraAudit.QSA

/-! The bounds are for finite conversions in the relative-error regime.
Both the leading operand and its residual must satisfy the rounding model. -/

local grind_pattern abs_sub_round => round x

/-- In units of a TF32 spacing, a normalized magnitude has at least 1024 units.
Rounding its nonnegative significand to the nearest integer breaks ties upward. -/
theorem tf32_mantissa (m : ℝ) (hm : 2^10 ≤ m) :
    |m - (round m : ℝ)| ≤ m / 2^11 := by grind

theorem tf32_two_plane (x hi lo : ℝ)
    (hhi : |x - hi| ≤ |x| / 2^11)
    (hlo : |x - hi - lo| ≤ |x - hi| / 2^11) :
    |x - (hi + lo)| ≤ |x| / 2^22 := by grind

theorem tf32_split_budget (x hi lo : ℝ)
    (hhi : |x - hi| ≤ |x| / 2^11)
    (hlo : |x - hi - lo| ≤ |x - hi| / 2^11) :
    |x - (hi + lo)| ≤ |x| / 2^21 := by grind

theorem three_mma_omission (ah al bh bl : ℝ) :
    (ah + al) * (bh + bl) - (ah * bh + ah * bl + al * bh) = al * bl := by linarith

/-- For low planes bounded by one half-ulp each, relative to their original inputs. -/
theorem low_product_bound (a al b bl : ℝ)
    (ha : |al| ≤ |a| / 2^11) (hb : |bl| ≤ |b| / 2^11) :
    |al * bl| ≤ |a * b| / 2^22 := by
      simp only [abs_mul] at *
      nlinarith [abs_nonneg al, abs_nonneg bl, abs_nonneg a, abs_nonneg b,
        mul_nonneg (abs_nonneg al) (abs_nonneg bl),
        mul_nonneg (abs_nonneg al) (abs_nonneg b),
        mul_nonneg (abs_nonneg a) (abs_nonneg al),
        mul_nonneg (abs_nonneg a) (abs_nonneg bl),
        mul_nonneg (abs_nonneg a) (abs_nonneg b),
        mul_nonneg (abs_nonneg b) (abs_nonneg bl)]

section Selection

attribute [local simp] abs_le

/-- A cardinality-k cut with a strict crossing margin is still a top-k cut
after perturbation. Indices can also enumerate cells carrying their block's score. -/
theorem topK_stable {ι : Type*} (chosen : Finset ι) (k : ℕ) (hk : chosen.card = k)
    (score approx : ι → ℝ) (ε : ℝ) (herr : ∀ i, |approx i - score i| ≤ ε)
    (hgap : ∀ i ∈ chosen, ∀ j ∉ chosen, score j + 2 * ε < score i) :
    chosen.card = k ∧ ∀ i ∈ chosen, ∀ j ∉ chosen, approx j < approx i := by
      refine ⟨?_, ?_⟩
      · subst hk
        rfl
      · intro i h j h1
        subst hk
        grind

local grind_pattern Finset.eq_of_subset_of_card_le => s.card, t.card

/-- A second implementation may break ties arbitrarily within either side.
Its weak cut must pick exactly the same set. -/
theorem topK_unique {ι : Type*} (chosen picked : Finset ι) (hk : chosen.card = picked.card)
    (score approx : ι → ℝ) (ε : ℝ) (herr : ∀ i, |approx i - score i| ≤ ε)
    (hgap : ∀ i ∈ chosen, ∀ j ∉ chosen, score j + 2 * ε < score i)
    (hpick : ∀ i ∈ picked, ∀ j ∉ picked, approx j ≤ approx i) :
    chosen = picked := by
      ext y
      first | (simp_all; done) | grind

/-- Opposite endpoint errors force a tie at the critical margin. The lower-index
block then wins even if its exact score was smaller. -/
theorem margin_tie (winner loser ε : ℝ) (hε : 0 < ε) (h : winner - loser = 2 * ε) :
    loser < winner ∧ |winner - ε - winner| ≤ ε ∧ |loser + ε - loser| ≤ ε ∧
      winner - ε = loser + ε := by
        refine ⟨?_, ?_⟩
        · linarith
        · refine ⟨?_, ?_⟩
          · grind
          · refine ⟨?_, ?_⟩
            · grind
            · linarith

theorem below_margin_reversal (winner loser ε : ℝ) (h : winner - loser < 2 * ε) :
    winner - ε < loser + ε := by linarith

end Selection
end TundraAudit.QSA
