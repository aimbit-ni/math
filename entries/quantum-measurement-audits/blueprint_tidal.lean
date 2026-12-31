-- SPDX-License-Identifier: MIT
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Orthogonal-detector signal amplitude bound:
-- Main goal: Under orthogonal detector settings (cA*cB + sA*sB = 0) on unit circles,
-- 4 * (cA * cB)^2 ≤ 1 (so the gravitational null-experiment signal amplitude |cA * cB| ≤ 1/2).

lemma orth_circle_sum (cA sA cB sB : ℝ)
    (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1)
    (horth : cA * cB + sA * sB = 0) :
    cA ^ 2 + cB ^ 2 = 1 := by grind (splits := 4) (ematch := 3)

lemma am_gm_unit_sum (u v : ℝ) (huv : u + v = 1) :
    4 * (u * v) ≤ 1 := by nlinarith [sq_nonneg (2 * u - 1), sq_nonneg (2 * v - 1)]

theorem null_signal_quarter_bound (cA sA cB sB : ℝ)
    (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1)
    (horth : cA * cB + sA * sB = 0) :
    4 * (cA * cB) ^ 2 ≤ 1 := by
  have hsum : cA ^ 2 + cB ^ 2 = 1 := orth_circle_sum cA sA cB sB hA hB horth
  have ham := am_gm_unit_sum (cA ^ 2) (cB ^ 2) hsum
  linarith [show (cA * cB) ^ 2 = cA ^ 2 * cB ^ 2 by ring]
