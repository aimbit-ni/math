-- SPDX-License-Identifier: MIT
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import SageAudit.Exclusion
noncomputable section
namespace SageAudit.Twins
open SageAudit.Exclusion (Q Pair Op)
abbrev Quad := Q × Q × Q × Q
abbrev Bath := Fin 4 → ℝ
def eps (i j : Q) : ℂ := !![0,1;-1,0] i j
def psi (x : Quad) : ℂ := eps x.1 x.2.2.1 * eps x.2.1 x.2.2.2 / 2
def localD (g : ℝ) (i j : Q) : ℂ := if i = j then 1 else ↑(Real.exp (-2*g))
def rho (g : Bath) : Op Quad := Matrix.of fun x y =>
  psi x * star (psi y) * localD (g 0) x.1 y.1 * localD (g 1) x.2.1 y.2.1 *
  localD (g 2) x.2.2.1 y.2.2.1 * localD (g 3) x.2.2.2 y.2.2.2
def reducePair (D : Op Quad) (f : Pair → Q → Q → Quad) : Op Pair :=
  Matrix.of fun x y => ∑ i, ∑ j, D (f x i j) (f y i j)
def r01 (g : Bath) := reducePair (rho g) (fun x i j => (x.1,x.2,i,j))
def r02 (g : Bath) := reducePair (rho g) (fun x i j => (x.1,i,x.2,j))
def r03 (g : Bath) := reducePair (rho g) (fun x i j => (x.1,i,j,x.2))
def r13 (g : Bath) := reducePair (rho g) (fun x i j => (i,x.1,j,x.2))
def attenuation (g : Bath) (i j : Fin 4) := Real.exp (-2 * g i) * Real.exp (-2 * g j)
def mixed : Op Pair := Matrix.diagonal (fun _ => 1/4)
def damped (v : ℝ) : Op Pair := Matrix.of fun x y =>
  eps x.1 x.2 * eps y.1 y.2 * (if x = y then 1 else (v : ℂ)) / 2
/-- Negative XX expectation, in the computational basis. -/
def vis (D : Op Pair) : ℝ :=
  -(D (0,0) (1,1) + D (0,1) (1,0) + D (1,0) (0,1) + D (1,1) (0,0)).re
/-- Twice the signed coherence across the split 0 | 123, with spectators traced. -/
def cut (D : Op Quad) : ℝ := -2 * (∑ i : Q, ∑ j : Q, D (0,i,1,j) (1,i,0,j)).re

attribute [local simp] eps psi localD rho r01 r02 r03 r13 mixed damped attenuation vis cut
attribute [local simp] Fin.sum_univ_two Fintype.sum_prod_type Fin.forall_fin_two Prod.forall Matrix.diagonal_apply

attribute [local simp] star_div₀ star_ofNat Complex.star_def Matrix.of_apply Complex.ext_iff

lemma entries {D E : Op Pair}
    (h00 : ∀ i j, D (0,0) (i,j) = E (0,0) (i,j))
    (h01 : ∀ i j, D (0,1) (i,j) = E (0,1) (i,j))
    (h10 : ∀ i j, D (1,0) (i,j) = E (1,0) (i,j))
    (h11 : ∀ i j, D (1,1) (i,j) = E (1,1) (i,j)) :
    ∀ a b c d : Q, D (a,b) (c,d) = E (a,b) (c,d) :=
  Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨h00,h01⟩, Fin.forall_fin_two.mpr ⟨h10,h11⟩⟩
lemma row {D E : Op Pair} (x : Pair)
    (h : (D x (0,0) = E x (0,0) ∧ D x (0,1) = E x (0,1)) ∧
         (D x (1,0) = E x (1,0) ∧ D x (1,1) = E x (1,1))) :
    ∀ c d : Q, D x (c,d) = E x (c,d) :=
  Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr h.1, Fin.forall_fin_two.mpr h.2⟩

lemma elem_sum (f : Q → Q → ℂ) :
    (∑ i, ∑ j, f i j) = f 0 0 + f 0 1 + (f 1 0 + f 1 1) := by norm_num
lemma pt_apply (D : Op Quad) (f : Pair → Q → Q → Quad) (x y : Pair) :
    reducePair D f x y = D (f x 0 0) (f y 0 0) + D (f x 0 1) (f y 0 1) +
      (D (f x 1 0) (f y 1 0) + D (f x 1 1) (f y 1 1)) :=
  elem_sum (fun i j => D (f x i j) (f y i j))

attribute [local simp] pt_apply


lemma diag_sample (g : Bath) : r01 g (0,0) (0,0) = 1/4 := by norm_num

lemma row01_00 (g : Bath) :
    (r01 g (0,0) (0,0) = mixed (0,0) (0,0) ∧ r01 g (0,0) (0,1) = mixed (0,0) (0,1)) ∧
    (r01 g (0,0) (1,0) = mixed (0,0) (1,0) ∧ r01 g (0,0) (1,1) = mixed (0,0) (1,1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma row01_01 (g : Bath) :
    (r01 g (0,1) (0,0) = mixed (0,1) (0,0) ∧ r01 g (0,1) (0,1) = mixed (0,1) (0,1)) ∧
    (r01 g (0,1) (1,0) = mixed (0,1) (1,0) ∧ r01 g (0,1) (1,1) = mixed (0,1) (1,1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma row01_10 (g : Bath) :
    (r01 g (1,0) (0,0) = mixed (1,0) (0,0) ∧ r01 g (1,0) (0,1) = mixed (1,0) (0,1)) ∧
    (r01 g (1,0) (1,0) = mixed (1,0) (1,0) ∧ r01 g (1,0) (1,1) = mixed (1,0) (1,1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma row01_11 (g : Bath) :
    (r01 g (1,1) (0,0) = mixed (1,1) (0,0) ∧ r01 g (1,1) (0,1) = mixed (1,1) (0,1)) ∧
    (r01 g (1,1) (1,0) = mixed (1,1) (1,0) ∧ r01 g (1,1) (1,1) = mixed (1,1) (1,1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma trace01 (g : Bath) : ∀ a b c d : Q, r01 g (a,b) (c,d) = mixed (a,b) (c,d) :=
  entries (D := r01 g) (E := mixed)
    (row (0,0) (row01_00 g))
    (row (0,1) (row01_01 g))
    (row (1,0) (row01_10 g))
    (row (1,1) (row01_11 g))
lemma row03_00 (g : Bath) :
    (r03 g (0,0) (0,0) = mixed (0,0) (0,0) ∧ r03 g (0,0) (0,1) = mixed (0,0) (0,1)) ∧
    (r03 g (0,0) (1,0) = mixed (0,0) (1,0) ∧ r03 g (0,0) (1,1) = mixed (0,0) (1,1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma row03_01 (g : Bath) :
    (r03 g (0,1) (0,0) = mixed (0,1) (0,0) ∧ r03 g (0,1) (0,1) = mixed (0,1) (0,1)) ∧
    (r03 g (0,1) (1,0) = mixed (0,1) (1,0) ∧ r03 g (0,1) (1,1) = mixed (0,1) (1,1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma row03_10 (g : Bath) :
    (r03 g (1,0) (0,0) = mixed (1,0) (0,0) ∧ r03 g (1,0) (0,1) = mixed (1,0) (0,1)) ∧
    (r03 g (1,0) (1,0) = mixed (1,0) (1,0) ∧ r03 g (1,0) (1,1) = mixed (1,0) (1,1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma row03_11 (g : Bath) :
    (r03 g (1,1) (0,0) = mixed (1,1) (0,0) ∧ r03 g (1,1) (0,1) = mixed (1,1) (0,1)) ∧
    (r03 g (1,1) (1,0) = mixed (1,1) (1,0) ∧ r03 g (1,1) (1,1) = mixed (1,1) (1,1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma trace03 (g : Bath) : ∀ a b c d : Q, r03 g (a,b) (c,d) = mixed (a,b) (c,d) :=
  entries (D := r03 g) (E := mixed)
    (row (0,0) (row03_00 g))
    (row (0,1) (row03_01 g))
    (row (1,0) (row03_10 g))
    (row (1,1) (row03_11 g))
lemma row02_00 (g : Bath) :
    (r02 g (0,0) (0,0) = (damped (attenuation g 0 2)) (0,0) (0,0) ∧ r02 g (0,0) (0,1) = (damped (attenuation g 0 2)) (0,0) (0,1)) ∧
    (r02 g (0,0) (1,0) = (damped (attenuation g 0 2)) (0,0) (1,0) ∧ r02 g (0,0) (1,1) = (damped (attenuation g 0 2)) (0,0) (1,1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

def fringe (x y : ℝ) : ℂ :=
  (1/2 : ℂ) * star (-1/2:ℂ) * x * y + (-1/2:ℂ) * star (1/2:ℂ) * x * y
lemma quarter_m (x y : ℂ) :
    (1/2 : ℂ)*(-1/2)*x*y + (-1/2:ℂ)*(1/2)*x*y = -(x*y)/2 := by ring
lemma star_plus : star (1/2:ℂ) = 1/2 := by norm_num
lemma star_minus : star (-1/2:ℂ) = -1/2 := by norm_num
lemma fringe_eq (x y : ℝ) : fringe x y = -((↑(x*y)):ℂ)/2 :=
  (congrArg₂ (fun a b : ℂ => (1/2:ℂ)*a*x*y + (-1/2:ℂ)*b*x*y) star_minus star_plus).trans
    ((quarter_m x y).trans (congrArg (fun z : ℂ => -z/2) (Complex.ofReal_mul x y).symm))
lemma damp_forward (v : ℝ) : damped v (0,1) (1,0) = -(v:ℂ)/2 := by norm_num
lemma damp_back (v : ℝ) : damped v (1,0) (0,1) = -(v:ℂ)/2 := by norm_num
lemma half_re (v : ℝ) : (-(v:ℂ)/2).re = -v/2 := by norm_num
lemma cut_real (v : ℝ) : -2 * (-v/2) = v := by linarith
attribute [local simp] fringe

lemma rest02_01 (g : Bath) :
    r02 g (0,1) (0,0) = (damped (attenuation g 0 2)) (0,1) (0,0) ∧
    r02 g (0,1) (0,1) = (damped (attenuation g 0 2)) (0,1) (0,1) ∧
    r02 g (0,1) (1,1) = (damped (attenuation g 0 2)) (0,1) (1,1) := by
      refine ⟨?_, ?_⟩
      · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma active02_01 (g : Bath) :
    r02 g (0,1) (1,0) = fringe (Real.exp (-2*g 0)) (Real.exp (-2*g 2)) := by norm_num

lemma row02_01 (g : Bath) :
    (r02 g (0,1) (0,0) = (damped (attenuation g 0 2)) (0,1) (0,0) ∧ r02 g (0,1) (0,1) = (damped (attenuation g 0 2)) (0,1) (0,1)) ∧
    (r02 g (0,1) (1,0) = (damped (attenuation g 0 2)) (0,1) (1,0) ∧ r02 g (0,1) (1,1) = (damped (attenuation g 0 2)) (0,1) (1,1)) :=
  let h := rest02_01 g
  let e := (active02_01 g).trans ((fringe_eq _ _).trans (damp_forward (attenuation g 0 2)).symm)
  ⟨⟨h.1,h.2.1⟩,e,h.2.2⟩

lemma rest02_10 (g : Bath) :
    r02 g (1,0) (0,0) = (damped (attenuation g 0 2)) (1,0) (0,0) ∧
    r02 g (1,0) (1,0) = (damped (attenuation g 0 2)) (1,0) (1,0) ∧
    r02 g (1,0) (1,1) = (damped (attenuation g 0 2)) (1,0) (1,1) := by
      refine ⟨?_, ?_⟩
      · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma active02_10 (g : Bath) :
    r02 g (1,0) (0,1) = fringe (Real.exp (-2*g 0)) (Real.exp (-2*g 2)) := by norm_num

lemma row02_10 (g : Bath) :
    (r02 g (1,0) (0,0) = (damped (attenuation g 0 2)) (1,0) (0,0) ∧ r02 g (1,0) (0,1) = (damped (attenuation g 0 2)) (1,0) (0,1)) ∧
    (r02 g (1,0) (1,0) = (damped (attenuation g 0 2)) (1,0) (1,0) ∧ r02 g (1,0) (1,1) = (damped (attenuation g 0 2)) (1,0) (1,1)) :=
  let h := rest02_10 g
  let e := (active02_10 g).trans ((fringe_eq _ _).trans (damp_back (attenuation g 0 2)).symm)
  ⟨⟨h.1,e⟩,h.2.1,h.2.2⟩

lemma row02_11 (g : Bath) :
    (r02 g (1,1) (0,0) = (damped (attenuation g 0 2)) (1,1) (0,0) ∧ r02 g (1,1) (0,1) = (damped (attenuation g 0 2)) (1,1) (0,1)) ∧
    (r02 g (1,1) (1,0) = (damped (attenuation g 0 2)) (1,1) (1,0) ∧ r02 g (1,1) (1,1) = (damped (attenuation g 0 2)) (1,1) (1,1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma trace02 (g : Bath) : ∀ a b c d : Q,
    r02 g (a,b) (c,d) = damped (attenuation g 0 2) (a,b) (c,d) :=
  entries (D := r02 g) (E := (damped (attenuation g 0 2)))
    (row (0,0) (row02_00 g))
    (row (0,1) (row02_01 g))
    (row (1,0) (row02_10 g))
    (row (1,1) (row02_11 g))
lemma row13_00 (g : Bath) :
    (r13 g (0,0) (0,0) = (damped (attenuation g 1 3)) (0,0) (0,0) ∧ r13 g (0,0) (0,1) = (damped (attenuation g 1 3)) (0,0) (0,1)) ∧
    (r13 g (0,0) (1,0) = (damped (attenuation g 1 3)) (0,0) (1,0) ∧ r13 g (0,0) (1,1) = (damped (attenuation g 1 3)) (0,0) (1,1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma rest13_01 (g : Bath) :
    r13 g (0,1) (0,0) = (damped (attenuation g 1 3)) (0,1) (0,0) ∧
    r13 g (0,1) (0,1) = (damped (attenuation g 1 3)) (0,1) (0,1) ∧
    r13 g (0,1) (1,1) = (damped (attenuation g 1 3)) (0,1) (1,1) := by
      refine ⟨?_, ?_⟩
      · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma active13_01 (g : Bath) :
    r13 g (0,1) (1,0) = fringe (Real.exp (-2*g 1)) (Real.exp (-2*g 3)) := by norm_num

lemma row13_01 (g : Bath) :
    (r13 g (0,1) (0,0) = (damped (attenuation g 1 3)) (0,1) (0,0) ∧ r13 g (0,1) (0,1) = (damped (attenuation g 1 3)) (0,1) (0,1)) ∧
    (r13 g (0,1) (1,0) = (damped (attenuation g 1 3)) (0,1) (1,0) ∧ r13 g (0,1) (1,1) = (damped (attenuation g 1 3)) (0,1) (1,1)) :=
  let h := rest13_01 g
  let e := (active13_01 g).trans ((fringe_eq _ _).trans (damp_forward (attenuation g 1 3)).symm)
  ⟨⟨h.1,h.2.1⟩,e,h.2.2⟩

lemma rest13_10 (g : Bath) :
    r13 g (1,0) (0,0) = (damped (attenuation g 1 3)) (1,0) (0,0) ∧
    r13 g (1,0) (1,0) = (damped (attenuation g 1 3)) (1,0) (1,0) ∧
    r13 g (1,0) (1,1) = (damped (attenuation g 1 3)) (1,0) (1,1) := by
      refine ⟨?_, ?_⟩
      · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma active13_10 (g : Bath) :
    r13 g (1,0) (0,1) = fringe (Real.exp (-2*g 1)) (Real.exp (-2*g 3)) := by norm_num

lemma row13_10 (g : Bath) :
    (r13 g (1,0) (0,0) = (damped (attenuation g 1 3)) (1,0) (0,0) ∧ r13 g (1,0) (0,1) = (damped (attenuation g 1 3)) (1,0) (0,1)) ∧
    (r13 g (1,0) (1,0) = (damped (attenuation g 1 3)) (1,0) (1,0) ∧ r13 g (1,0) (1,1) = (damped (attenuation g 1 3)) (1,0) (1,1)) :=
  let h := rest13_10 g
  let e := (active13_10 g).trans ((fringe_eq _ _).trans (damp_back (attenuation g 1 3)).symm)
  ⟨⟨h.1,e⟩,h.2.1,h.2.2⟩

lemma row13_11 (g : Bath) :
    (r13 g (1,1) (0,0) = (damped (attenuation g 1 3)) (1,1) (0,0) ∧ r13 g (1,1) (0,1) = (damped (attenuation g 1 3)) (1,1) (0,1)) ∧
    (r13 g (1,1) (1,0) = (damped (attenuation g 1 3)) (1,1) (1,0) ∧ r13 g (1,1) (1,1) = (damped (attenuation g 1 3)) (1,1) (1,1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num
      · refine ⟨?_, ?_⟩
        · norm_num
        · norm_num

lemma trace13 (g : Bath) : ∀ a b c d : Q,
    r13 g (a,b) (c,d) = damped (attenuation g 1 3) (a,b) (c,d) :=
  entries (D := r13 g) (E := (damped (attenuation g 1 3)))
    (row (0,0) (row13_00 g))
    (row (0,1) (row13_01 g))
    (row (1,0) (row13_10 g))
    (row (1,1) (row13_11 g))

lemma pair_ext {A B : Op Pair} (h : ∀ a b c d : Q, A (a,b) (c,d) = B (a,b) (c,d)) : A = B := by
  ext x
  rename_i j
  (apply Complex.ext <;> (solve_by_elim (maxDepth := 3)))
lemma mixed_x : vis mixed = 0 := by norm_num
lemma damped_x (v : ℝ) : vis (damped v) = v := by norm_num

lemma closure (g : Bath) :
    attenuation g 0 2 * attenuation g 1 3 = Real.exp (-2 * (g 0 + g 1 + g 2 + g 3)) := by
      simp [SageAudit.Twins.attenuation]
      (simp only [← Real.exp_add]; congr 1; ring)
lemma budget_sum (a b c d : ℝ) (ha : a = 0) (hc : c = 0) (hd : d = b) :
    d^2 - (a^2 + b^2 + c^2) = 0 := by
      subst ha
      subst hc
      subst hd
      norm_num

theorem norm_four : (∑ x : Quad, ‖psi x‖ ^ 2) = 1 := by norm_num

theorem four_marginals (g : Bath) :
    r01 g = mixed ∧ r03 g = mixed ∧
    r02 g = damped (attenuation g 0 2) ∧ r13 g = damped (attenuation g 1 3) :=
  ⟨pair_ext (trace01 g), pair_ext (trace03 g), pair_ext (trace02 g), pair_ext (trace13 g)⟩

lemma cut_coherence (v : ℝ) : -2 * (damped v (0,1) (1,0)).re = v :=
  (congrArg (fun x : ℝ => -2*x) ((congrArg Complex.re (damp_forward v)).trans (half_re v))).trans
    (cut_real v)
lemma cut_value (g : Bath) : cut (rho g) = attenuation g 0 2 :=
  (congrArg (fun D : Op Pair => -2 * (D (0,1) (1,0)).re) (four_marginals g).2.2.1).trans
    (cut_coherence _)

theorem parallel_budget (g : Bath) :
    vis (r01 g) = 0 ∧ vis (r03 g) = 0 ∧ vis (r02 g) = attenuation g 0 2 ∧
    vis (r13 g) = attenuation g 1 3 ∧
    cut (rho g)^2 - (vis (r01 g)^2 + vis (r02 g)^2 + vis (r03 g)^2) = 0 ∧
    vis (r02 g) * vis (r13 g) = Real.exp (-2 * (g 0 + g 1 + g 2 + g 3)) :=
  let h := four_marginals g
  let h01 := (congrArg vis h.1).trans mixed_x
  let h03 := (congrArg vis h.2.1).trans mixed_x
  let h02 := (congrArg vis h.2.2.1).trans (damped_x _)
  let h13 := (congrArg vis h.2.2.2).trans (damped_x _)
  ⟨h01, h03, h02, h13,
    budget_sum _ _ _ _ h01 h03 ((cut_value g).trans h02.symm),
    (congrArg₂ (· * ·) h02 h13).trans (closure g)⟩
end SageAudit.Twins
