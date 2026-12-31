-- SPDX-License-Identifier: MIT
import SageAudit.MembraneGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
noncomputable section
namespace SageAudit.Collapse
structure Frame where
  mass : ℝ
  drag : ℝ
  stiffness : ℝ
  rest : ℝ
  load : ℝ
  lo : ℝ
  hi : ℝ

/-- Elastic force plus the attractive load `b.load / r ^ 2`. Physically `r > 0`; at `r = 0` the load term is `0` by
Mathlib's convention. -/
def force (b : Frame) (r : ℝ) := b.stiffness * (r - b.rest) + b.load / r^2
/-- Load margin relative to `b.hi ^ 2`. For `b.hi = 0` Mathlib sets the quotient to `0`. -/
def margin (b : Frame) := (b.load - b.stiffness * ((4/27) * b.rest^3)) / b.hi^2

lemma gap_positive (K A B : ℝ) (hk : 0 < K) (h : B < A/K) : 0 < A-K*B := by ((have := (lt_div_iff₀ (by assumption)).mp h); linarith)
lemma numerator (K A B r s : ℝ) (hk : 0 < K) (h : r^2*(s-r) ≤ B) :
    A-K*B ≤ K*(r-s)*r^2 + A := by nlinarith
lemma uniform_bound (c r u x : ℝ) (hp : 0 < c) (hr : 0 < r) (hu : r ≤ u)
    (h : c ≤ x) : 0 < c/u^2 ∧ c/u^2 ≤ x/r^2 := by
      refine ⟨?_, ?_⟩
      · refine div_pos hp (pow_pos (one_div_pos.mp (div_pos zero_lt_one (inv_pos.mp ?_))) 2)
        (apply _root_.inv_pos_of_pos <;> linarith)
      · (gcongr <;> linarith)
lemma slope_fraction (K A r s : ℝ) (hr : 0 < r) :
    (K*(r-s)*r^2+A)/r^2 = K*(r-s)+A/r^2 := by ((try simp only); field_simp; done)

theorem fold_margin (b : Frame) (hK : 0 < b.stiffness) (hs : 0 ≤ b.rest)
    (hf : (4/27) * b.rest^3 < b.load / b.stiffness) (hl : 0 < b.lo)
    (r : ℝ) (hr : b.lo ≤ r) (hu : r ≤ b.hi) :
    0 < margin b ∧ margin b ≤ force b r :=
  let hpos := lt_of_lt_of_le hl hr
  let hb := SageAudit.MembraneGeometry.cosmo_fold_cubic_bound r b.rest hpos hs
  let hu' := uniform_bound _ _ _ _ (gap_positive _ _ _ hK hf) hpos hu
    (numerator _ _ _ _ _ hK hb)
  ⟨hu'.1, hu'.2.trans_eq (slope_fraction _ _ _ _ hpos)⟩

def impulse (b : Frame) (R v : ℝ → ℝ) (t : ℝ) := b.mass * v t + b.drag * R t
def rate (b : Frame) (v a : ℝ → ℝ) (t : ℝ) := b.mass * a t + b.drag * v t

lemma impulse_deriv (b : Frame) (R v a : ℝ → ℝ) (t : ℝ)
    (hR : HasDerivAt R (v t) t) (hv : HasDerivAt v (a t) t) :
    HasDerivAt (impulse b R v) (rate b v a t) t :=
  (hv.const_mul b.mass).add (hR.const_mul b.drag)
lemma mv (f d : ℝ → ℝ) (h : ∀ x, 0 ≤ x → HasDerivAt f (d x) x)
    (t u : ℝ) (ht : 0 ≤ t) (hu : t < u) :
    ∃ c ∈ Set.Ioo t u, d c = (f u - f t)/(u-t) :=
  exists_hasDerivAt_eq_slope f d hu
    (continuousOn_of_forall_continuousAt (fun x hx => (h x (ht.trans hx.1)).continuousAt))
    (fun x hx => h x (ht.trans hx.1.le))
lemma linear_drop (p q c t z : ℝ) (ht : 0 < t)
    (he : z = (q-p)/(t-0)) (hz : z ≤ -c) : q ≤ p - c*t := by
      subst he
      ((have := (div_le_iff₀ (by positivity)).mp hz); linarith)
lemma impulse_fall (f d : ℝ → ℝ) (c : ℝ)
    (h : ∀ x, 0 ≤ x → HasDerivAt f (d x) x) (hb : ∀ x, 0 ≤ x → d x ≤ -c)
    (t : ℝ) (ht : 0 < t) : f t ≤ f 0 - c*t :=
  (mv f d h 0 t le_rfl ht).elim (fun x hx =>
    linear_drop _ _ _ _ _ ht hx.2 (hb x hx.1.1.le))
lemma late_linear (p c B t : ℝ) (h : p-B < t*c) : p-c*t<B := by linarith

lemma late_point (p c B t : ℝ) (hc : 0 < c) (ht : max 0 ((p-B)/c) < t) :
    0 < t ∧ p - c*t < B :=
  ⟨(max_lt_iff.mp ht).1, late_linear _ _ _ _ ((div_lt_iff₀ hc).mp (max_lt_iff.mp ht).2)⟩

lemma late_time (p c B : ℝ) (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ p - c*t < B :=
  (exists_gt (max 0 ((p-B)/c))).elim (fun t ht => ⟨t, late_point _ _ _ _ hc ht⟩)
lemma unit_slope (a b t v : ℝ) (he : v = (b-a)/(t+1-t)) : v = b-a := by
  subst he
  norm_num
lemma late_contradiction (l u R₁ R₂ R₃ M G v p c t s : ℝ)
    (hm : 0 < M) (hg : 0 ≤ G) (hlo : 0 < l) (hc : 0 < c)
    (h₁ : R₁ ≤ u) (h₂ : l < R₂) (h₃ : l < R₃) (hv : v = R₂ - R₁)
    (ht : p - c*t < M*(l-u)) (hs : t < s) (hfall : M*v+G*R₃ ≤ p - c*s) :
    False := by
      subst hv
      nlinarith [sq_nonneg (l + M), sq_nonneg (l - M), sq_nonneg (c + t), sq_nonneg (c - t), sq_nonneg (u + M), sq_nonneg (u - M), sq_nonneg (c + s), sq_nonneg (c - s), sq_nonneg (R₃ + G), sq_nonneg (R₃ - G)]

lemma one_later (t : ℝ) : t < t+1 := by norm_num

lemma cannot_stay (b : Frame) (R v a : ℝ → ℝ)
    (hM : 0 < b.mass) (hG : 0 ≤ b.drag) (hl : 0 < b.lo) (hc : 0 < margin b)
    (hstay : ∀ t, 0 ≤ t → b.lo < R t)
    (hu : ∀ t, 0 ≤ t → R t ≤ b.hi)
    (hR : ∀ t, 0 ≤ t → HasDerivAt R (v t) t)
    (hP : ∀ t, 0 ≤ t → HasDerivAt (impulse b R v) (rate b v a t) t)
    (hB : ∀ t, 0 ≤ t → rate b v a t ≤ -margin b) : False :=
  let fall := impulse_fall _ _ _ hP hB
  (late_time (impulse b R v 0) _ (b.mass * (b.lo - b.hi)) hc).elim fun t ht =>
    (mv R v hR t _ ht.1.le (one_later t)).elim fun s hs =>
      let hs0 := ht.1.trans hs.1.1
      late_contradiction _ _ _ _ _ _ _ _ _ _ _ _ hM hG hl hc (hu t ht.1.le)
        (hstay _ (ht.1.trans (one_later t)).le) (hstay _ hs0.le)
        (unit_slope _ _ _ _ hs.2) ht.2 hs.1.1 (fall s hs0)
lemma hit_positive (R : ℝ → ℝ) (l t : ℝ) (h0 : l < R 0)
    (ht : 0 ≤ t) (he : R t = l) : 0 < t := by
      subst he
      grind (splits := 4) (ematch := 3)
lemma crossing (R : ℝ → ℝ) (l t : ℝ) (h0 : l < R 0) (ht : 0 ≤ t)
    (hc : ContinuousOn R (Set.Ici 0)) (hr : R t ≤ l) :
    ∃ x ∈ Set.Icc (0:ℝ) t, R x = l :=
  intermediate_value_Icc' ht (hc.mono Set.Icc_subset_Ici_self) ⟨hr, h0.le⟩

lemma no_hit_stay (R : ℝ → ℝ) (l : ℝ) (h0 : l < R 0)
    (hc : ContinuousOn R (Set.Ici 0)) (hn : ¬∃ t : ℝ, 0 < t ∧ R t = l) :
    ∀ t, 0 ≤ t → l < R t :=
  fun t ht => lt_of_not_ge (fun hr =>
    (crossing R l t h0 ht hc hr).elim (fun x hx => hn ⟨x, hit_positive R l x h0 hx.1.1 hx.2, hx.2⟩))
lemma force_to_rate (p f c : ℝ) (h : p+f=0) (hfc : c ≤ f) : p ≤ -c := by linarith

theorem finite_cutoff (b : Frame) (R v a : ℝ → ℝ)
    (hM : 0 < b.mass) (hG : 0 ≤ b.drag)
    (hK : 0 < b.stiffness) (hs : 0 ≤ b.rest)
    (hf : (4/27) * b.rest^3 < b.load / b.stiffness) (hl : 0 < b.lo)
    (h0 : b.lo < R 0) (hc : ContinuousOn R (Set.Ici 0))
    (hsol : ∀ t : ℝ, 0 ≤ t → b.lo < R t →
      R t ≤ b.hi ∧ HasDerivAt R (v t) t ∧ HasDerivAt v (a t) t ∧
      b.mass * a t + b.drag * v t + force b (R t) = 0) :
    ∃ t : ℝ, 0 < t ∧ R t = b.lo :=
  Classical.byContradiction fun hn =>
    let stay := no_hit_stay R b.lo h0 hc hn
    let sol := fun t ht => hsol t ht (stay t ht)
    let bound := fun t ht => fold_margin b hK hs hf hl (R t) (stay t ht).le (sol t ht).1
    cannot_stay b R v a hM hG hl (bound 0 le_rfl).1 stay (fun t ht => (sol t ht).1)
      (fun t ht => (sol t ht).2.1)
      (fun t ht => impulse_deriv b R v a t (sol t ht).2.1 (sol t ht).2.2.1)
      (fun t ht => force_to_rate _ _ _ (sol t ht).2.2.2 (bound t ht).2)
end SageAudit.Collapse
