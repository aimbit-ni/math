-- SPDX-License-Identifier: MIT
import XAlgoAudit.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Live intervals in the ranker mask, a shared-context transformer,
    reserved-zero hashing and the cosine retrieval component. -/
namespace XAlgoAudit.Phoenix
noncomputable section
open scoped RealInnerProductSpace
open Finset

/-- Half-open ranges, including the possibility of a padding gap. -/
def visible (lo hi start limit q k : ℕ) : Prop :=
  (lo ≤ k ∧ k < hi ∧ ((lo ≤ q ∧ q < hi) ∨ (start ≤ q ∧ q < limit))) ∨
  (start ≤ q ∧ q < limit ∧ start ≤ k ∧ k < limit ∧ q = k)

variable {u h c i j q k a b : ℕ}

theorem row_forward (hi : i < c) (hk : k < u+h ∨ k = u+h+i) :
    visible 0 (u+h) (u+h) (u+h+c) (u+h+i) k := by simp only [XAlgoAudit.Phoenix.visible] at *; omega

theorem exact_candidate_row (hi : i < c) :
    visible 0 (u+h) (u+h) (u+h+c) (u+h+i) k ↔ k < u+h ∨ k = u+h+i := by
      constructor
      · intro h1
        simp only [XAlgoAudit.Phoenix.visible] at *; omega
      · intro h1
        simp only [XAlgoAudit.Phoenix.visible] at *; omega

theorem context_closed (hq : q < u+h) :
    visible 0 (u+h) (u+h) (u+h+c) q k ↔ k < u+h := by
      constructor
      · intro h1
        fun_induction Nat.add u h <;> simp_all [XAlgoAudit.Phoenix.visible]
        · rename_i x
          omega
        · rename_i x b h2
          omega
      · intro h1
        simp_all [visible]

theorem no_cross_candidate (hne : i ≠ j) :
    ¬ visible 0 (u+h) (u+h) (u+h+c) (u+h+i) (u+h+j) := by
      intro h1
      fun_induction Nat.add u h <;> simp_all [XAlgoAudit.Phoenix.visible]

theorem padded_query (hq : h ≤ q) (hq' : q < a) : ¬ visible 0 h a b q k := by
  intro h1
  grind [XAlgoAudit.Phoenix.visible]

theorem padded_key (hk : h ≤ k) (hk' : k < a) : ¬ visible 0 h a b q k := by
  intro h1
  grind [XAlgoAudit.Phoenix.visible]

theorem contiguous_tail (hq : b ≤ q) (ha : h ≤ a) (hb : a ≤ b) :
    ¬ visible 0 h a b q k := by
      intro h1
      grind [XAlgoAudit.Phoenix.visible]

theorem no_indirect_leak (ha : h ≤ a) (h₁ : visible 0 h a b q i)
    (h₂ : visible 0 h a b i k) : visible 0 h a b q k := by simp only [visible] at *; omega

theorem overlapping_intervals : visible 0 3 2 4 3 2 ∧ (3 : ℕ) ≠ 2 := by
  refine ⟨?_, ?_⟩
  · simp_all [XAlgoAudit.Phoenix.visible]
  · intro h
    first | assumption | rfl | contradiction

/-- Queries after the boundary share the same rotary rotaryPosition. -/
def rotaryPosition (boundary index : ℕ) := if boundary ≤ index then boundary else index

theorem shared_position : rotaryPosition (u+h) (u+h+i) = rotaryPosition (u+h) (u+h+j) := by fun_induction Nat.add u h <;> simp_all [XAlgoAudit.Phoenix.rotaryPosition]

theorem changed_padding_policy (hp : h ≤ k) (hk : k < a) (hq : a ≤ q) (hb : q < b) :
    visible 0 a a b q k ∧ ¬ visible 0 h a b q k := by
      refine ⟨?_, ?_⟩
      · simp_all [XAlgoAudit.Phoenix.visible]
      · intro h1
        grind [XAlgoAudit.Phoenix.visible]

/-- Equal logits give a uniform causal average on a two-token batch. -/
def causalPair (x y : ℚ) : ℚ × ℚ := (x, (x+y)/2)

theorem causal_swap_failure : causalPair 2 0 ≠ (causalPair 0 2).swap := by
  intro h
  simp_all [XAlgoAudit.Phoenix.causalPair]

theorem causal_swap_iff (x y : ℚ) : causalPair y x = (causalPair x y).swap ↔ x = y := by
  constructor
  · intro h
    grind [XAlgoAudit.Phoenix.causalPair]
  · intro h
    subst h
    simp_all [XAlgoAudit.Phoenix.causalPair]

abbrev Token (d : ℕ) := Fin d → ℝ

/-- Root-mean-square normalization with gain `g`. If the root is zero, the result is `0` by Mathlib's convention; this cannot happen
for `eps > 0`. -/
def rms {d : ℕ} (g : Token d) (eps : ℝ) (x : Token d) : Token d :=
  fun i => g i * x i / Real.sqrt (eps + (∑ j, (x j)^2) / d)

structure Block (d heads : ℕ) where
  logits : Fin heads → Token d → Token d → ℝ
  value : Fin heads → Token d → Token d
  project : (Fin heads → Token d) → Token d
  mlp : Token d → Token d
  gain₁ : Token d
  gain₂ : Token d
  eps : ℝ

variable {d n m r : ℕ}

def head {t : ℕ} (l : Block d r) (z : Fin t → Token d)
    (x : Token d) (s : Fin r) : Token d :=
  let w := fun i => Real.exp (l.logits s x (z i))
  fun j => (∑ i, w i * l.value s (z i) j) / ∑ i, w i

def attend {t : ℕ} (l : Block d r) (z : Fin t → Token d) (x : Token d) : Token d :=
  let norm := rms l.gain₁ l.eps
  let y := x + l.project (head l (norm ∘ z) (norm x))
  y + l.mlp (rms l.gain₂ l.eps y)

/-- One live row for each context token, plus the query candidate itself. -/
def row (z : Fin n → Token d) (x : Token d) := Fin.cons (α := fun _ : Fin (n+1) => Token d) x z

/-- Compile each layer into a new context and a pointwise candidate map.
    No token-dependent state is shared between different candidate rows. -/
def network (z : Fin n → Token d) : List (Block d r) → Token d → Token d
  | [] => id
  | l :: ls => fun x => network (fun j => attend l z (z j)) ls (attend l (row z x) x)

def transformerScore (ls : List (Block d r)) (readout : Token d → ℝ)
    (z : Fin n → Token d) (xs : Fin c → Token d) (i : Fin c) :=
  readout (network z ls (xs i))

variable (ls : List (Block d r)) (out : Token d → ℝ) (z : Fin n → Token d)
  (xs : Fin c → Token d)

theorem reindex_batch (f : Fin m → Fin c) :
    transformerScore ls out z (xs ∘ f) = transformerScore ls out z xs ∘ f := by
      funext x
      rfl

theorem candidate_permutation (π : Equiv.Perm (Fin c)) (idx : Fin c) :
    transformerScore ls out z (fun j => xs (π j)) idx = transformerScore ls out z xs (π idx) := by rfl

theorem singleton_invariance (idx : Fin c) :
    transformerScore ls out z (fun _ : Fin 1 => xs idx) 0 = transformerScore ls out z xs idx := by rfl

theorem batch_replacement (ys : Fin m → Token d) (p : Fin c) (t : Fin m)
    (same : xs p = ys t) : transformerScore ls out z xs p = transformerScore ls out z ys t := by simp_all [transformerScore]

theorem batch_step (l : Block d r) :
    transformerScore (l :: ls) out z xs =
    transformerScore ls out (fun j => attend l z (z j)) (fun p => attend l (row z (xs p)) (xs p)) := by
      funext x
      rfl

theorem row_context (x : Token d) (idx : Fin n) : row z x idx.succ = z idx := by rfl

theorem head_mass_pos (l : Block d r) (x : Token d) (s : Fin r) :
    0 < ∑ j : Fin (n+1), Real.exp (l.logits s x (row z x j)) := by exact Finset.sum_pos fun j _ => by positivity (by exact Finset.univ_nonempty)

/-- Vectorized evaluation updates the entire candidate array at each layer. -/
def batchRun : List (Block d r) → (Fin n → Token d) → (Fin c → Token d) → Fin c → Token d
  | [], _, cs => cs
  | l :: rest, ctx, cs => batchRun rest (fun j => attend l ctx (ctx j))
      (fun p => attend l (row ctx (cs p)) (cs p))

theorem batch_compilation (idx : Fin c) : batchRun ls z xs idx = network z ls (xs idx) := by induction ls generalizing z xs <;> simp_all [XAlgoAudit.Phoenix.batchRun, XAlgoAudit.Phoenix.network]

theorem batch_equivariance (f : Fin m → Fin c) (idx : Fin m) :
    out (batchRun ls z (xs ∘ f) idx) = out (batchRun ls z xs (f idx)) := by simp [XAlgoAudit.Phoenix.batch_compilation]

theorem batch_singleton (idx : Fin c) :
    out (batchRun ls z (fun _ : Fin 1 => xs idx) 0) = out (batchRun ls z xs idx) := by fun_induction XAlgoAudit.Phoenix.batchRun ls z xs generalizing idx <;> simp_all [XAlgoAudit.Phoenix.batchRun]

/-- Inference GQA visits *all* keys in blocks through the last history key.
    The query is live, and block size is 128 in the example. -/
def historyVisit (lastKey key : ℕ) := key / 128 ≤ lastKey / 128

theorem mixed_tile_leak : historyVisit 125 126 ∧
    ¬ visible 0 126 126 128 127 126 := by
      refine ⟨?_, ?_⟩
      · simp only [historyVisit] at *; omega
      · intro h
        simp only [visible] at *; omega

theorem aligned_tile_safe (lastKey key : ℕ) (aligned : lastKey % 128 = 127)
    (later : lastKey < key) : ¬ historyVisit lastKey key := by
      intro h
      grind [XAlgoAudit.Phoenix.historyVisit, XAlgoAudit.Phoenix.context_closed, XAlgoAudit.Phoenix.padded_query, XAlgoAudit.Phoenix.padded_key, XAlgoAudit.Phoenix.changed_padding_policy, XAlgoAudit.Phoenix.no_cross_candidate, XAlgoAudit.Phoenix.no_indirect_leak, XAlgoAudit.Phoenix.contiguous_tail, XAlgoAudit.Phoenix.overlapping_intervals]

theorem tile_padding_hole : historyVisit 2 1 ∧ ¬ visible 0 1 3 4 3 1 := by
  refine ⟨?_, ?_⟩
  · simp only [historyVisit] at *; omega
  · intro h
    apply XAlgoAudit.Phoenix.padded_key <;> (try assumption) <;> solve_by_elim (maxDepth := 3)

theorem mixed_tile_score : ((126:ℚ)*0+128+0)/128 ≠ (126*0+0)/127 := by
  intro h
  norm_num at *

/-- M is the number of usable buckets, excluding padding. The affine
    intermediate supplied by raw may already have wrapped to machine width. -/
def bucket (M off raw idNum : ℕ) := if idNum = 0 then 0 else off + raw % M + 1

theorem bucket_limit (hm : 0 < m) : a + k % m + 1 ≤ a + m := by have := Nat.mod_lt k hm; omega

theorem bucket_lower (hi : i ≠ 0) : a < bucket m a k i := by simp_all [XAlgoAudit.Phoenix.bucket]

theorem live_bounds (hm : 0 < m) (hi : i ≠ 0) :
    a < bucket m a k i ∧ bucket m a k i ≤ a+m := by
      refine ⟨?_, ?_⟩
      · simp_all [XAlgoAudit.Phoenix.bucket]
      · simp_all [XAlgoAudit.Phoenix.bucket]; linarith [Nat.mod_lt k hm]

theorem disjoint_tables (hm : 0 < m) (hi : i ≠ 0) (hj : j ≠ 0) (hab : a+m ≤ b) :
    bucket m a k i < bucket n b q j := by simp_all [XAlgoAudit.Phoenix.bucket]; linarith [Nat.mod_lt k hm, Nat.zero_le (q % n)]

theorem alias_iff (hi : i ≠ 0) (hj : j ≠ 0) :
    bucket m a k i = bucket m a q j ↔ k % m = q % m := by
      constructor
      · intro h
        simp_all [XAlgoAudit.Phoenix.bucket]
      · intro h
        simp_all [XAlgoAudit.Phoenix.bucket]

theorem periodic_alias (hi : i ≠ 0) (hj : j ≠ 0) :
    bucket m a (k+m) i = bucket m a k j := by fun_induction Nat.add k m <;> simp_all [XAlgoAudit.Phoenix.bucket]

theorem single_bucket_collapse (hi : i ≠ 0) (hj : j ≠ 0) :
    bucket 1 a k i = bucket 1 a q j := by
      rw [XAlgoAudit.Phoenix.alias_iff hi hj]
      omega

abbrev Signature (k m : ℕ) := Fin k → Fin m

def lookup (table : Fin m → Token d) (w : Fin k → ℝ) (sig : Signature k m) :
    Token d := fun j => ∑ s, w s * table (sig s) j

theorem lookup_alias (table : Fin m → Token d) (w : Fin k → ℝ) (f : ℕ → Signature k m)
    (same : ∀ s, f i s = f j s) : lookup table w (f i) = lookup table w (f j) := by simp_all [lookup, funext_iff]

theorem oov_without_extension (table : Fin m → Token d) (w : Fin k → ℝ)
    (f : ℕ → Signature k m) (newId : ℕ) (coord : Fin d) (v : ℝ)
    (hc : ∀ s, table (f newId s) coord = v) :
    lookup table w (f newId) coord = (∑ s, w s) * v := by
      simp [lookup, hc, Finset.sum_mul]

theorem cancellation (table : Fin m → Token d) (t : Fin m) (w : Fin k → ℝ)
    (hw : ∑ s, w s = 0) (coord : Fin d) :
    lookup table w (fun _ => t) coord = 0 := by simp_all [lookup, ← Finset.sum_mul]

/-- Uniform independent signature against a fixed signature. The number of signatures is never zero, because `s` is one of them. -/
def collision (s : Signature k m) : ℚ :=
  (∑ t : Signature k m, if t = s then (1 : ℚ) else 0) / Fintype.card (Signature k m)

theorem collision_probability (s : Signature k m) : collision s = 1 / (m : ℚ)^k := by simp [XAlgoAudit.Phoenix.collision]

theorem two_hash_bias : collision (fun _ : Fin 2 => (0 : Fin 4)) = 1/16 := by
  rw [XAlgoAudit.Phoenix.collision_probability fun x => 0]
  rfl

/-- Inner product with a fixed one-hot key, one independent table per slot. For `m = 0` there are signatures only if `k = 0`, and
then the sum is empty. -/
def meanOverlap (s : Signature k m) (w : Fin k → ℚ) :=
  ∑ t : Fin k, w t ^ 2 * ((∑ b : Fin m, if b = s t then (1 : ℚ) else 0) / m)

theorem expected_distortion (s : Signature k m) (w : Fin k → ℚ) :
    meanOverlap s w = (∑ t, w t ^ 2) / m := by simp [meanOverlap, ← Finset.sum_mul, div_eq_mul_inv]

theorem shared_table_cross_terms (a b : ℝ) :
    (a+b)^2 - (a^2+b^2) = 2*a*b := by linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cosine similarity of two towers. It is `0` if `x = 0` or `y = 0`, since Mathlib sets `0 / 0 = 0`. -/
def retrieve (x y : E) := ⟪x, y⟫ / (‖x‖ * ‖y‖)

theorem cosine_bound (x y : E) : |retrieve x y| ≤ 1 := by apply _root_.abs_real_inner_div_norm_mul_norm_le_one

theorem tower_swap (x y : E) : retrieve x y = retrieve y x := by simp_all [retrieve, real_inner_comm, mul_comm]

theorem zero_tower (x : E) : retrieve x 0 = 0 := by simp [XAlgoAudit.Phoenix.retrieve]

theorem identical_tower (x : E) (hx : x ≠ 0) : retrieve x x = 1 := by simp_all [retrieve, pow_two]

theorem normalized_dot (x y : E) : retrieve x y = ⟪NormedSpace.normalize x, NormedSpace.normalize y⟫ := by simp_all [retrieve, NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_comm, mul_assoc]

theorem positive_scale (x y : E) (s : ℝ) (hs : 0 < s) : retrieve x (s • y) = retrieve x y := by simp (disch := assumption) [normalized_dot, NormedSpace.normalize_smul_of_pos]

theorem antipodal (x : E) (hx : x ≠ 0) : retrieve x (-x) = -1 := by simp_all [retrieve, pow_two]

theorem unit_distance (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    retrieve x y = (2 - ‖x-y‖^2)/2 := by simp_all [retrieve, real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two, pow_two]; ring

end
end XAlgoAudit.Phoenix
