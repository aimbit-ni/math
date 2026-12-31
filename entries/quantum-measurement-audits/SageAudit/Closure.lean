-- SPDX-License-Identifier: MIT
import SageAudit.Twins
noncomputable section
namespace SageAudit.Twins
open SageAudit.Exclusion (Q Pair Op)

def flipBit (i : Q) : Q := if i = 0 then 1 else 0
def flipped (x : Quad) : Quad :=
  (flipBit x.1, flipBit x.2.1, flipBit x.2.2.1, flipBit x.2.2.2)
/-- The expectation of X ⊗ X ⊗ X ⊗ X from all sixteen anti-diagonal entries. -/
def fourX (D : Op Quad) : ℝ := ∑ x, (D x (flipped x)).re
def r12 (g : Bath) := reducePair (rho g) (fun x i j => (i,x.1,x.2,j))

attribute [local simp] flipBit flipped fourX eps psi localD rho attenuation
attribute [local simp] Fin.sum_univ_two Fintype.sum_prod_type Matrix.of_apply
attribute [local simp] star_plus star_minus star_div₀ star_ofNat Complex.star_def

def leg (x : ℂ) (a b c d : ℝ) : ℝ := (x * star x * a * b * c * d).re
attribute [local simp] leg
def fourTerms (a b c d : ℝ) :=
  leg (1/2) a b c d + leg (-1/2) a b c d + (leg (-1/2) a b c d + leg (1/2) a b c d)
attribute [local simp] fourTerms
def scan (D : Op Quad) (i j : Q) : ℝ :=
  ∑ k : Q, ∑ l : Q, (D (i,j,k,l) (flipped (i,j,k,l))).re
attribute [local simp] scan
lemma split_scan (D : Op Quad) :
    fourX D = scan D 0 0 + scan D 0 1 + (scan D 1 0 + scan D 1 1) := by norm_num
lemma scan00 (g : Bath) :
    scan (rho g) 0 0 = leg (1/2) (Real.exp (-2*g 0)) (Real.exp (-2*g 1))
      (Real.exp (-2*g 2)) (Real.exp (-2*g 3)) := by norm_num
lemma scan01 (g : Bath) :
    scan (rho g) 0 1 = leg (-1/2) (Real.exp (-2*g 0)) (Real.exp (-2*g 1))
      (Real.exp (-2*g 2)) (Real.exp (-2*g 3)) := by norm_num
lemma scan10 (g : Bath) :
    scan (rho g) 1 0 = leg (-1/2) (Real.exp (-2*g 0)) (Real.exp (-2*g 1))
      (Real.exp (-2*g 2)) (Real.exp (-2*g 3)) := by norm_num
lemma scan11 (g : Bath) :
    scan (rho g) 1 1 = leg (1/2) (Real.exp (-2*g 0)) (Real.exp (-2*g 1))
      (Real.exp (-2*g 2)) (Real.exp (-2*g 3)) := by norm_num
lemma expand_four (g : Bath) :
    fourX (rho g) = fourTerms (Real.exp (-2*g 0)) (Real.exp (-2*g 1))
      (Real.exp (-2*g 2)) (Real.exp (-2*g 3)) :=
  (split_scan (rho g)).trans (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (scan00 g) (scan01 g))
    (congrArg₂ (· + ·) (scan10 g) (scan11 g)))
lemma plus_term (a b c d : ℝ) : leg (1/2) a b c d = 1/2 * (1/2) * a * b * c * d := by norm_num
lemma minus_term (a b c d : ℝ) : leg (-1/2) a b c d = 1/2 * (1/2) * a * b * c * d := by norm_num
lemma sum4 (a b c d q : ℝ) (h : q = 1/2 * (1/2) * a * b * c * d) :
    q + q + (q + q) = a * c * (b * d) := by
      subst h
      linarith
lemma collapse_four (a b c d : ℝ) : fourTerms a b c d = a * c * (b * d) :=
  (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (plus_term a b c d) (minus_term a b c d))
    (congrArg₂ (· + ·) (minus_term a b c d) (plus_term a b c d))).trans (sum4 a b c d _ rfl)

lemma four_body_product (g : Bath) :
    fourX (rho g) = attenuation g 0 2 * attenuation g 1 3 :=
  (expand_four g).trans (collapse_four _ _ _ _)

lemma strict_cross (a b c d t : ℝ) (hz : a = 0) (he : c*d = Real.exp t) :
    a*b < c*d := by
      subst hz
      generalize c * d = y at *
      subst he
      (rw [MulZeroClass.zero_mul] <;> positivity)

theorem measured_closure (g : Bath) :
    fourX (rho g) = vis (r02 g) * vis (r13 g) ∧
    fourX (rho g) = Real.exp (-2 * (g 0 + g 1 + g 2 + g 3)) ∧
    vis (r03 g) * vis (r12 g) < vis (r02 g) * vis (r13 g) :=
  let h := parallel_budget g
  let e := h.2.2.2.2.2
  let f := (four_body_product g).trans (closure g)
  ⟨f.trans e.symm, f, strict_cross _ _ _ _ _ h.2.1 e⟩
end SageAudit.Twins
