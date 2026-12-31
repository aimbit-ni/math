-- SPDX-License-Identifier: MIT
import XAlgoAudit.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite real semantics of head fusion and the two diversification paths.
    Nonfinite machine values are tested separately. -/
namespace XAlgoAudit.Value
noncomputable section

inductive Action where
  | favorite | reply | retweet | photoExpand | videoOpen | click | openLink | profileClick | vqv | share | dm | copyLink | dwell | quotePost | quotedClick | quotedVqv | dwellTime | clickTime | videoContinuation | userContinuation | profileSeconds | follow | uninterested | blockAuthor | muteAuthor | report | skip | unexplored | postVideo | grok | future | dormantFav | dormantDwell | dormantLargeDwell | dormantLargeFav | dormantRT | dormantEither
  deriving DecidableEq

structure Signals where
  pred : Action → Option ℝ
  completion : Option ℝ
  longEnough : Bool
  mutualFollow : Bool
  replyPost : Bool
  repost : Bool
  inNetwork : Bool
  vqvEligible : Bool
  quotedEligible : Bool

structure Params where
  weight : Action → ℝ
  replyBoost : ℝ
  dwellBoost : ℝ
  completionWeight : ℝ
  includeOon : Bool
  multiplicative : Bool
  bias : ℝ
  exponent : ℝ
  powerOffset : ℝ

def boost (mutualFollow replyPost repost : Bool) (base extra : ℝ) :=
  if mutualFollow && !replyPost && !repost then base + extra else base

def clip (lo hi x : ℝ) := min hi (max lo x)
def complete (longEnough : Bool) (p : Option ℝ) :=
  if longEnough then clip 0 1 (p.getD 0) else 0

def term (p : Option ℝ) (w : ℝ) := p.getD 0 * w

/-- Continuation and profile slots contain conditional seconds. Future is centered. -/
def contribution (w : Params) (s : Signals) (a : Action) : ℝ :=
  let wt := w.weight a
  let boosted := boost s.mutualFollow s.replyPost s.repost wt
  let t := term (s.pred a) wt
  match a with
  | .reply => term (s.pred a) (boosted w.replyBoost)
  | .dwell => term (s.pred a) (boosted w.dwellBoost)
  | .vqv => if s.vqvEligible then t else 0
  | .quotedVqv => if s.quotedEligible then t else 0
  | .unexplored => if w.includeOon || s.inNetwork then t else 0
  | .videoContinuation => (s.pred .videoOpen).getD 0 * t *
      (1 + w.completionWeight * complete s.longEnough s.completion)
  | .userContinuation => (s.pred .videoOpen).getD 0 * t
  | .profileSeconds => (s.pred .profileClick).getD 0 * t
  | .dormantFav | .dormantDwell | .dormantLargeDwell | .dormantLargeFav
  | .dormantRT | .dormantEither => if s.inNetwork then t else 0
  | _ => t

def actions : List Action := [.favorite, .reply, .retweet, .photoExpand, .videoOpen, .click, .openLink, .profileClick, .vqv, .share, .dm, .copyLink, .dwell, .quotePost, .quotedClick, .quotedVqv, .dwellTime, .clickTime, .videoContinuation, .userContinuation, .profileSeconds, .follow, .uninterested, .blockAuthor, .muteAuthor, .report, .skip, .unexplored, .postVideo, .grok, .future, .dormantFav, .dormantDwell, .dormantLargeDwell, .dormantLargeFav, .dormantRT, .dormantEither]
def positive : List Action := [.favorite, .reply, .retweet, .photoExpand, .videoOpen, .click, .openLink, .profileClick, .vqv, .share, .dm, .copyLink, .dwell, .quotePost, .quotedClick, .quotedVqv, .follow, .unexplored, .postVideo, .grok, .dormantFav, .dormantDwell, .dormantLargeDwell, .dormantLargeFav, .dormantRT, .dormantEither]
def negative : List Action := [.uninterested, .blockAuthor, .muteAuthor, .report]

def negMass (w : Params) :=
  -((negative.map w.weight).sum + if w.multiplicative then 0 else w.weight .skip)
def total (w : Params) :=
  (positive.map w.weight).sum + negMass w + if w.multiplicative then w.bias else 0

def offset (t n x : ℝ) :=
  if t = 0 then max x 0 else if x < 0 then (x+n)/t*(1/1000) else x+1/1000

def undo (t n y : ℝ) :=
  if t = 0 then y else if y < 1/1000 then y/(1/1000)*t-n else y-1/1000

def skipFactor (p : Option ℝ) (e b : ℝ) :=
  match p with
  | none => 1
  | some x => (max (x + max b (1/100)) (1/1000000)) ^ e

def multiply (engage skip time : ℝ) :=
  if engage < 0 then engage else skip * engage * (1 + max time 0)

def raw (w : Params) (s : Signals) :=
  if w.multiplicative then
    let es := actions.filter (fun a => a != .dwellTime && a != .skip)
    multiply ((es.map (contribution w s)).sum + w.bias)
      (skipFactor (s.pred .skip) w.exponent w.powerOffset) (contribution w s .dwellTime)
  else (actions.map (contribution w s)).sum

def fused (w : Params) (s : Signals) (cached : Option ℝ) :=
  let value := offset (total w) (negMass w) (raw w s)
  if w.multiplicative then value else cached.getD value

def classScale (level engagement dwell score time : ℝ) :=
  let d := if 1/1000 ≤ score then clip 0 score time else 0
  level * (engagement * (score - d) + dwell * d)

def preScale (t n weighted bonus factor : ℝ) :=
  let x := undo t n weighted + bonus
  offset t n (if 0 ≤ x then factor*x else x)

def diversity (decay floorValue power : ℝ) := (1-floorValue) * decay^power + floorValue

/-- Shifts the log-odds of `p` toward the global logit, with the shift clipped to `limit`. At `p = 1` the quotient
`p / (1 - p)` and its logarithm are `0` by Mathlib's convention, so there the log-odds count as `0`. -/
def recentered (p user globalLogit limit : ℝ) :=
  let delta := clip (-limit) limit (user-globalLogit)
  1 / (1 + Real.exp (-(Real.log (p/(1-p)) - delta)))

def probabilityBlend (p target strength : ℝ) :=
  if 1/10000000 ≤ p ∧ p ≤ 1-1/10000000 then
    clip (1/10000000) (1-1/10000000) ((1-strength)*p + strength*target)
  else p

def debias (p user globalLogit limit strength : ℝ) :=
  probabilityBlend p (recentered p user globalLogit limit) strength

variable {x y t n w p q : ℝ}

theorem head_partition : actions.length = 37 ∧ actions.Nodup ∧
    (actions.filter (fun a => a != .dwellTime && a != .skip)).length = 35 := by
      refine ⟨?_, ?_⟩
      · aesop (add safe Matrix.PosSemidef.conjTranspose_mul_mul_same)
      · refine ⟨?_, ?_⟩
        · simp [actions]
        · aesop (add safe Matrix.PosSemidef.conjTranspose_mul_mul_same)

theorem cached_additive (cfg : Params) (s : Signals) (h : cfg.multiplicative = false) :
    fused cfg s (some x) = x := by simp_all [fused]

theorem cache_bypassed (cfg : Params) (s : Signals) (h : cfg.multiplicative = true) :
    fused cfg s (some x) = fused cfg s none := by simp_all [fused]

theorem positive_action (hw : 0 < w) (hp : p < q) :
    x + term (some p) w < x + term (some q) w := by simp_all [term]

theorem negative_action (hw : w < 0) (hp : p < q) :
    x + term (some q) w < x + term (some p) w := by simp_all [term]

theorem missing_vs_negative (hw : w < 0) (hp : 0 < p) :
    term (some p) w < term none w := by simp only [term, Option.getD]; nlinarith

theorem no_probability_cap : term (some 2) 5 = 10 ∧ term (some (-1)) (-4) = 4 := by
  refine ⟨?_, ?_⟩
  · norm_num [term]
  · simp_all [term]

theorem completion_limits (p : Option ℝ) : 0 ≤ complete true p ∧ complete true p ≤ 1 := by
  refine ⟨?_, ?_⟩
  · simp_all [complete, clip]
  · simp_all [complete, clip]

theorem completion_gate : complete false (some 2) = 0 ∧ complete true (some 2) = 1 := by
  refine ⟨?_, ?_⟩
  · rfl
  · simp_all [complete, clip]

theorem boost_margin : term (some p) (boost true false false w x) - term (some p) w = p*x := by grind [XAlgoAudit.Value.term, XAlgoAudit.Value.boost]

theorem excluded_reply_or_repost (r s : Bool) (h : r = true ∨ s = true) :
    boost true r s w x = w := by cases r <;> cases s <;> simp_all [boost]

theorem july_change : term (some (1/20)) (boost true false false 5 20) -
    term (some (1/20)) (boost true false false 5 15) = 1/4 := by norm_num [term, boost]

theorem offset_nonnegative_branch (ht : t ≠ 0) (hx : 0 ≤ x) :
    undo t n (offset t n x) = x := by simp_all [undo, offset]; split_ifs <;> linarith

theorem negative_roundtrip (ht : 0 < t) (hx : x < 0) (hn : n ≤ t) :
    undo t n (offset t n x) = x := by simp only [undo, offset]; split_ifs <;> first | linarith | (field_simp at *; nlinarith)

theorem negative_below_mass : offset 2 1 (-2) = -1/2000 := by norm_num [offset]

theorem zero_total_loss : undo 0 0 (offset 0 0 (-2)) = 0 := by simp_all [offset, undo]

theorem jump_at_zero (hx : x < 0) : offset 2 1 x < 1/2000 ∧ offset 2 1 0 = 1/1000 := by
  refine ⟨?_, ?_⟩
  · simp_all [offset]; linarith
  · simp_all [offset]

theorem sign_inversion : offset (-1) 1 (-2) > offset (-1) 1 (-1) := by norm_num [offset]

theorem inverse_failure : undo 1 2 (offset 1 2 (-1/2)) = 1/2000 := by norm_num [offset, undo]

theorem offset_monotone (ht : 0 < t) (hn : n ≤ t) (hxy : x ≤ y) :
    offset t n x ≤ offset t n y := by simp only [offset]; split_ifs <;> first | linarith | (field_simp; nlinarith)

theorem negative_engagement (hx : x < 0) : multiply x p t = x := by simp_all [multiply]

theorem floor_skip : skipFactor (some (-1)) 1 0 = 1/1000000 := by norm_num [skipFactor]

theorem zero_exponent (b : ℝ) : skipFactor (some p) 0 b = 1 := by simp_all [skipFactor]

theorem negative_time_floor (hx : 0 ≤ x) (ht : t ≤ 0) : multiply x p t = p*x := by simp_all [multiply]

theorem class_neutral (a b : ℝ) : classScale a b b x t = a*b*x := by simp_all [classScale, clip]; split_ifs <;> nlinarith

theorem class_boundary_drop : classScale 1 1 0 (1/1000) 1 < classScale 1 1 0 (1/2000) 1 := by norm_num [classScale, clip]

theorem pre_negative : preScale 2 1 (1/4000) 0 10 = 1/4000 := by norm_num [preScale, offset, undo]

theorem first_author (decay floorValue : ℝ) : diversity decay floorValue 0 = 1 := by simp_all [diversity]

theorem centered_pair : (x-(x+y)/2)+(y-(x+y)/2) = 0 := by linarith

theorem continuation_drift : ((1/2:ℝ)*10 + 1/2*30)/(1/2+1/2) ≠
    (1/4*10+1/2*30)/(1/4+1/2) := by
      intro h
      norm_num at *

theorem outside_untouched (h : 1 < p) : debias p x y t w = p := by simp only [debias, probabilityBlend, clip, recentered]; split_ifs <;> linarith

theorem debias_midpoint : debias (1/2) x x 1 1 = 1/2 := by norm_num [debias, probabilityBlend, clip, recentered]

theorem blend_unit (hp : 1/10000000 ≤ p) (hq : p ≤ 1-1/10000000) :
    1/10000000 ≤ probabilityBlend p x w ∧ probabilityBlend p x w ≤ 1-1/10000000 := by
      refine ⟨?_, ?_⟩
      · simp only [probabilityBlend, clip]; split_ifs <;> grind
      · simp only [probabilityBlend, clip]; split_ifs <;> grind

theorem extrapolation : probabilityBlend (1/2) (1/4) (-1) = 3/4 := by norm_num [probabilityBlend, clip]

theorem stale_future (now trained : ℤ) (h : now ≤ trained) (age : ℤ) (ha : 0 < age) :
    ¬ age*1000 < now-trained := by
      intro h1
      omega

end
end XAlgoAudit.Value

namespace XAlgoAudit.DPP
noncomputable section
open Matrix Finset
open scoped Matrix

/-- Exponential quality weight of a normalized score. For `maxScore = 0` Mathlib sets the quotient to `0`, so the weight is `1`. -/
def quality (alpha score maxScore : ℝ) := Real.exp (alpha * (score / maxScore))
def alphaOf (theta : ℝ) := let t := min (1 - 1/1000000) (max 0 theta); t / (2*(1-t))

variable {n d : ℕ}

def kernel (q : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :=
  diagonal q * S * diagonal q

theorem kernel_entry (q : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    kernel q S i j = q i * q j * S i j := by simp_all [kernel, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring

theorem gram_psd (V : Matrix (Fin d) (Fin n) ℝ) : (Vᴴ * V).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self V

theorem weighted_gram (V : Matrix (Fin d) (Fin n) ℝ) (q : Fin n → ℝ) :
    kernel q (Vᴴ * V) = (V * diagonal q)ᴴ * (V * diagonal q) := by simp [kernel, Matrix.mul_assoc]

theorem weighted_psd (V : Matrix (Fin d) (Fin n) ℝ) (q : Fin n → ℝ) :
    (kernel q (Vᴴ * V)).PosSemidef := by simp only [weighted_gram, gram_psd]

theorem positive_quality (a s m : ℝ) : 0 < quality a s m := by
  simp only [XAlgoAudit.DPP.quality]
  positivity

theorem theta_endpoint : alphaOf 1 = 999999/2 := by norm_num [alphaOf]

theorem score_order {a m x y : ℝ} (ha : 0 < a) (hm : 0 < m) (hxy : x < y) :
    quality a x m < quality a y m := by simp only [quality, Real.exp_lt_exp]; gcongr

def residual (L : Matrix (Fin n) (Fin n) ℝ) (C : ℕ → Fin n → ℝ)
    (k : ℕ) (u i : Fin n) := L u i - ∑ t ∈ range k, C t u * C t i

/-- One Cholesky coefficient. For `pivot ≤ 0` the root is `0`, and Mathlib sets the quotient to `0`. -/
def coeff (cross pivot : ℝ) := cross / Real.sqrt pivot
def pivotUpdate (diag cross pivot : ℝ) := diag - (coeff cross pivot)^2

theorem residual_step (L : Matrix (Fin n) (Fin n) ℝ) (C : ℕ → Fin n → ℝ)
    (k : ℕ) (u i : Fin n) :
    residual L C (k+1) u i = residual L C k u i - C k u * C k i := by simp_all [residual, Finset.sum_range_succ]; ring

theorem schur_diagonal (a b p : ℝ) (hp : 0 < p) :
    pivotUpdate a b p = a - b^2/p := by simp (disch := positivity) [pivotUpdate, coeff, div_pow, Real.sq_sqrt]

theorem schur_cross (a b c p : ℝ) (hp : 0 < p) :
    a - coeff b p * coeff c p = a - b*c/p := by simp (disch := positivity) [coeff, div_mul_div_comm, Real.mul_self_sqrt]

theorem pivot_annihilation (p : ℝ) (hp : 0 < p) : pivotUpdate p p p = 0 := by simp (disch := positivity) [pivotUpdate, coeff, Real.sq_sqrt]

theorem duplicate (p : ℝ) (hp : 0 < p) : pivotUpdate p (-p) p = 0 := by simp (disch := positivity) [pivotUpdate, coeff, div_pow, Real.sq_sqrt]; field_simp; ring

theorem residual_decreases (a b p : ℝ) : pivotUpdate a b p ≤ a := by simp (disch := positivity) [pivotUpdate]; nlinarith

theorem indefinite_example : pivotUpdate 1 (1001/1000) 1 < 0 := by norm_num [pivotUpdate, coeff]

theorem threshold_guard (x : ℝ) (hx : 1/1000000 < x) : 0 < Real.sqrt x := by exact Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)])

theorem absolute_cutoff : 0 < pivotUpdate 1 (9999999/10000000) 1 ∧
    pivotUpdate 1 (9999999/10000000) 1 < 1/1000000 := by
      refine ⟨?_, ?_⟩
      · norm_num [pivotUpdate, coeff]
      · norm_num [pivotUpdate, coeff]

/-- Selection order is the column order. Each column has its prior
    coefficients above its diagonal and the square root of its pivot on it. -/
theorem cholesky_det (C : Matrix (Fin n) (Fin n) ℝ) (h : C.IsUpperTriangular) :
    (Cᵀ * C).det = ∏ i, (C i i)^2 := by simp (disch := assumption) [Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isUpperTriangular, Finset.prod_pow, ← pow_two]

theorem selected_det (L C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.IsUpperTriangular) (hL : L = Cᵀ * C) :
    L.det = ∏ i, (C i i)^2 := by
      subst hL
      simp (disch := assumption) [Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isUpperTriangular, Finset.prod_pow, ← pow_two]

theorem schur_det (A : Matrix (Fin n) (Fin n) ℝ) [Invertible A]
    (B : Matrix (Fin n) Unit ℝ) (D : Matrix Unit Unit ℝ) :
    (fromBlocks A B Bᵀ D).det = A.det * (D - Bᵀ * ⅟A * B).det := by exact Matrix.det_fromBlocks₁₁ A B Bᵀ D

theorem log_marginal (old pivot : ℝ) (ho : 0 < old) (hp : 0 < pivot) :
    Real.log (old*pivot) - Real.log old = Real.log pivot := by exact Eq.trans (congrArg (fun x => x - Real.log old) (Real.log_mul (by positivity) (by positivity))) (show Real.log old + Real.log pivot - Real.log old = Real.log pivot from by abel)

theorem greedy_log_order (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    Real.log x ≤ Real.log y := by gcongr

/-- Select columns in greedy order. The pivot at step k is the
    diagonal residual before subtracting the new Cholesky row. -/
theorem step_identity (L : Matrix (Fin n) (Fin n) ℝ) (C : ℕ → Fin n → ℝ)
    (k : ℕ) (u i : Fin n) (hp : 0 < residual L C k u u)
    (hc : C k i = coeff (residual L C k u i) (residual L C k u u)) :
    residual L C (k+1) i i =
      residual L C k i i - (residual L C k u i)^2 / residual L C k u u := by simp (disch := positivity) [residual_step, coeff, div_mul_div_comm, Real.mul_self_sqrt, pow_two, *]

/-- A completed elimination trace, with arbitrary selection order and positive pivots. -/
theorem determinant_telescope (K : Matrix (Fin d) (Fin d) ℝ) (u : Fin n → Fin d)
    (C : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ)
    (hC : C.IsUpperTriangular) (hK : K.submatrix u u = Cᵀ * C)
    (hp : ∀ i, 0 < p i) (hd : ∀ i, C i i = Real.sqrt (p i)) :
    (K.submatrix u u).det = ∏ i, p i := by
      rw [selected_det _ C hC hK]
      exact Finset.prod_congr rfl fun i _ => by rw [hd, Real.sq_sqrt (hp i).le]

theorem block_log_gain (A : Matrix (Fin n) (Fin n) ℝ) [Invertible A]
    (B : Matrix (Fin n) Unit ℝ) (D : Matrix Unit Unit ℝ)
    (ha : 0 < A.det) (hp : 0 < (D - Bᵀ * ⅟A * B).det) :
    Real.log (fromBlocks A B Bᵀ D).det - Real.log A.det =
      Real.log (D - Bᵀ * ⅟A * B).det := by rw [schur_det, log_marginal] <;> assumption

/-- A normalized correlation matrix after two tiny parallel vectors lose
    their mutual edge, while each keeps its edge to a third, larger vector. -/
theorem cutoff_indefinite :
    (!![1,0,1; 0,1,1; 1,1,1] : Matrix (Fin 3) (Fin 3) ℝ).det = -1 := by simp [Matrix.det_fin_three]

/-- The scan invariant is maintained by keeping the larger residual. -/
def winner (v : Fin n → ℝ) (best next : Fin n) :=
  if v best < v next then next else best

theorem greedy_step (v : Fin n → ℝ) (best next i : Fin n) (h : v i ≤ v best) :
    v i ≤ v (winner v best next) ∧ v next ≤ v (winner v best next) := by
      refine ⟨?_, ?_⟩
      · unfold winner; split <;> linarith
      · unfold winner; split <;> linarith

def windowFactor (weight cosine sid : ℝ) :=
  1 - weight * min 1 (cosine^2 + sid)

theorem duplicate_window (x : ℝ) : x * windowFactor 1 1 0 = 0 := by simp_all [windowFactor]

theorem window_not_schur : windowFactor 1 (3/5) 0 * windowFactor 1 (4/5) 0 = 144/625 ∧
    (1:ℝ) - (3/5)^2 - (4/5)^2 = 0 := by
      refine ⟨?_, ?_⟩
      · norm_num [windowFactor, min_def, max_def]
      · norm_num

theorem sid_saturation : windowFactor 1 (4/5) (1/2) = 0 := by norm_num [windowFactor, min_def, max_def]


end
end XAlgoAudit.DPP
