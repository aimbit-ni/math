-- SPDX-License-Identifier: MIT
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
noncomputable section
namespace SageAudit.Survival
open Filter
open scoped Topology
def survival {n : ℕ} (p : Fin n → ℝ) := ∏ i, (1 - p i)
/-- Arithmetic mean of `p`. For `n = 0` it is `0`, since Mathlib sets `0 / 0 = 0`. -/
def mean {n : ℕ} (p : Fin n → ℝ) := (∑ i, p i) / n
/-- Survival of `n` steps with the same loss `k / N`. For `N = 0` Mathlib sets this loss to `0`. -/
def homogeneous (k N : ℝ) (n : ℕ) := survival (fun _ : Fin n => k/N)

variable {n : ℕ}
attribute [local simp] survival mean Fin.sum_univ_two Fin.prod_univ_two
lemma homogeneous_product (n : ℕ) (u : ℝ) :
    survival (fun _ : Fin n => u) = (1-u)^n := by norm_num
lemma positive_den (k N : ℝ) (h : 0 < k) (hle : k ≤ N) : 0 < N := by linarith
lemma fraction_range (x : ℝ) (h : 0 < x) (hb : x ≤ 1) : 0 ≤ 1-x ∧ 1-x < 1 := by
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

lemma ratio (k N : ℝ) (h : 0 < k) (hle : k ≤ N) : 0 ≤ 1 - k/N ∧ 1-k/N < 1 :=
  let hn := positive_den k N h hle
  fraction_range _ (div_pos h hn) ((div_le_one hn).mpr hle)
lemma finite_mean (p : Fin n → ℝ) (hn : 0 < n) :
    (∑ i, (1 - p i)) / n = 1 - mean p := by ((try simp only [SageAudit.Survival.mean, ne_eq]); field_simp; first | done | ring1 | (simp [hn.ne']; done))
lemma count (n : ℕ) : (∑ _ : Fin n, (1 : ℝ)) = n := by norm_num
lemma product_one (z : Fin n → ℝ) : (∏ i, z i ^ (1:ℝ)) = ∏ i, z i := by norm_num
lemma sum_one (z : Fin n → ℝ) : (∑ i, 1 * z i) = ∑ i, z i := by norm_num
lemma positive_size (n : ℕ) (hn : 0 < n) : 0 < ∑ _ : Fin n, (1:ℝ) := by norm_num [*]
lemma amgm (z : Fin n → ℝ) (hn : 0 < n) (hz : ∀ i, 0 ≤ z i) :
    (∏ i, z i) ^ (n:ℝ)⁻¹ ≤ (∑ i, z i) / n :=
  let g := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) z
    (fun _ _ => zero_le_one) (positive_size n hn) (fun i _ => hz i)
  let a := congrArg₂ (fun x u : ℝ => x ^ u⁻¹) (product_one z) (count n)
  let b := congrArg₂ (fun x u : ℝ => x / u) (sum_one z) (count n)
  a.symm.trans_le (g.trans_eq b)
lemma power_bound (x y : ℝ) (hn : 0 < n) (hx : 0 ≤ x)
    (h : x ^ (n:ℝ)⁻¹ ≤ y) : x ≤ y ^ n :=
  (Real.rpow_inv_natCast_pow hx hn.ne').symm.trans_le
    (pow_le_pow_left₀ (Real.rpow_nonneg hx _) h _)
lemma product_bound (z : Fin n → ℝ) (hn : 0 < n) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / n)^n :=
  power_bound _ _ hn (Finset.prod_nonneg (fun i _ => hz i)) (amgm z hn hz)

theorem fluctuation_cost (p : Fin 2 → ℝ) :
    (1 - mean p)^2 - survival p = (p 0 - p 1)^2 / 4 := by (simp only [pow_succ] at *; (simp_all; ring))

lemma flat_curve (k N : ℝ) : homogeneous k N = (fun n : ℕ => (1-k/N)^n) :=
  funext (fun n => homogeneous_product n (k/N))

theorem constant_survival (k N : ℝ) (h : 0 < k) (hle : k ≤ N) :
    (∀ n, homogeneous k N n = (1-k/N)^n) ∧ Tendsto (homogeneous k N) atTop (𝓝 0) :=
  let hr := ratio k N h hle
  ⟨fun n => homogeneous_product n (k/N),
    (flat_curve k N).symm ▸ tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2⟩

theorem schedule_bound {n : ℕ} (p : Fin n → ℝ) (hn : 0 < n)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    survival p ≤ (1-mean p)^n ∧
    survival (fun _ : Fin n => mean p) = (1-mean p)^n :=
  ⟨(product_bound (fun i => 1 - p i) hn (fun i => sub_nonneg.mpr (hp i).2)).trans_eq
     (congrArg (fun x => x ^ n) (finite_mean p hn)), homogeneous_product _ _⟩
end SageAudit.Survival
