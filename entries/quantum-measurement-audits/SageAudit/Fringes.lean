-- SPDX-License-Identifier: MIT
import SageAudit.Breakthroughs
import Mathlib.Tactic
noncomputable section
namespace SageAudit.Fringes
open SageAudit.Breakthroughs

abbrev Axis := ℝ × ℝ
def corr (V : ℝ) (a b : Axis) := tidalSpinCorr a.1 a.2 b.1 b.2 V
def chsh (V : ℝ) (a a' b b' : Axis) :=
  -(corr V a b + corr V a b' + corr V a' b - corr V a' b')
def mirror (V : ℝ) (b : Axis) := chsh V (1,0) (0,1) b (b.1,-b.2)
def tilt (t : ℝ) : Axis := ((1-t^2)/(1+t^2), 2*t/(1+t^2))
def best (V : ℝ) : Axis := (1 / Real.sqrt (1 + V^2), V / Real.sqrt (1 + V^2))
def unitAxis (b : Axis) := b.1^2 + b.2^2 = 1

attribute [local simp] mirror chsh corr tidalSpinCorr unitAxis tilt best
lemma mirror_value (V : ℝ) (b : Axis) : mirror V b = 2 * (b.1 + V*b.2) := by
  simp [SageAudit.Fringes.mirror]
  linarith
lemma loss_identity (V x y : ℝ) (h : x^2 + y^2 = 1) :
    4 * (1 + V^2) - (2 * (x + V*y))^2 = 4 * (y - V*x)^2 := by grind (splits := 4) (ematch := 3)
lemma root_pos (V : ℝ) : 0 < Real.sqrt (1 + V^2) := by positivity
lemma root_sq (V : ℝ) : Real.sqrt (1 + V^2)^2 = 1 + V^2 := by (apply Real.sq_sqrt <;> positivity)
lemma best_norm (V r : ℝ) (hr : 0 < r) (he : r^2 = 1 + V^2) : (1/r)^2 + (V/r)^2 = 1 := by grind (splits := 4) (ematch := 3)
lemma best_score (V r : ℝ) (hr : 0 < r) (he : r^2 = 1 + V^2) : 2 * (1/r + V*(V/r)) = 2*r := by grind (splits := 4) (ematch := 3)
lemma tilt_norm (t : ℝ) : ((1-t^2)/(1+t^2))^2 + (2*t/(1+t^2))^2 = 1 := by (field_simp; ring)
lemma tilt_score (V t : ℝ) :
    2 * ((1-t^2)/(1+t^2) + V*(2*t/(1+t^2))) = 2 + 4*t*(V-t)/(1+t^2) := by (field_simp; ring)
lemma four_pos (t : ℝ) (ht : 0 < t) : 0 < 4*t := by linarith
lemma denom_pos (t : ℝ) : 0 < 1+t^2 := by positivity
lemma baseline (z : ℝ) : 2 < 2+z ↔ 0 < z := by
  constructor
  · intro h
    linarith
  · intro h
    linarith

lemma tilt_strict (V t : ℝ) (ht : 0 < t) :
    (2 < 2 + 4*t*(V-t)/(1+t^2) ↔ t < V) :=
  (baseline _).trans ((div_pos_iff_of_pos_right (denom_pos t)).trans
    ((mul_pos_iff_of_pos_left (four_pos t ht)).trans sub_pos))

theorem mirror_loss (V : ℝ) (b : Axis) (h : unitAxis b) :
    4 * (1 + V^2) - mirror V b ^ 2 = 4 * (b.2 - V * b.1)^2 :=
  (congrArg (fun z : ℝ => 4 * (1 + V^2) - z^2) (mirror_value V b)).trans
    (loss_identity V b.1 b.2 h)

theorem optimal_pair (V : ℝ) :
    unitAxis (best V) ∧ mirror V (best V) = 2 * Real.sqrt (1 + V^2) :=
  ⟨best_norm V _ (root_pos V) (root_sq V),
   (mirror_value V (best V)).trans (best_score V _ (root_pos V) (root_sq V))⟩

theorem tilt_window (V t : ℝ) (ht : 0 < t) :
    unitAxis (tilt t) ∧ (2 < mirror V (tilt t) ↔ t < V) :=
  ⟨tilt_norm t, (congrArg (fun z : ℝ => 2 < z)
    ((mirror_value V (tilt t)).trans (tilt_score V t))).to_iff.trans (tilt_strict V t ht)⟩
end SageAudit.Fringes
