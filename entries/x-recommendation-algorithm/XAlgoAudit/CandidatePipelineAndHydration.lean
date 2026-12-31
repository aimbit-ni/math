-- SPDX-License-Identifier: MIT
import XAlgoAudit.Basic
import Mathlib.Data.List.Perm.Basic

/-! Extensional stage semantics. Lists contain enabled components in registration order.
An inner none is a returned error. An absent outer result represents an unwind. -/
namespace XAlgoAudit.Pipeline

variable {Ω : Type*}

def collect (rs : List (Option (List Ω))) : List Ω :=
  rs.flatMap (fun r => r.getD [])

theorem source_append (a b : List (Option (List Ω))) :
    collect (a ++ b) = collect a ++ collect b := by simp [XAlgoAudit.Pipeline.collect]

theorem failed_source_isolated (a b : List (Option (List Ω))) :
    collect (a ++ none :: b) = collect a ++ collect b := by induction a <;> simp_all [XAlgoAudit.Pipeline.collect]

theorem source_order (a b : List (Option (List Ω))) (xs : List Ω) :
    collect (a ++ some xs :: b) = collect a ++ xs ++ collect b := by induction a <;> simp_all [XAlgoAudit.Pipeline.collect]

theorem source_multiplicity [DecidableEq Ω] (x : Ω) (a b : List (Option (List Ω))) (xs : List Ω) :
    (collect (a ++ some xs :: b)).count x =
    (collect a).count x + xs.count x + (collect b).count x := by simp only [source_order, List.count_append]

def joinSources (rs : List (Option (Option (List Ω)))) : Option (List Ω) :=
  if rs.any Option.isNone then none else some (collect (rs.filterMap id))

theorem source_panic_aborts (a b : List (Option (Option (List Ω)))) :
    joinSources (a ++ none :: b) = none := by induction a <;> simp_all [XAlgoAudit.Pipeline.joinSources]

abbrev Batch (Ω : Type*) := List (Option Ω)

def checked (n : ℕ) (ys : Batch Ω) : Batch Ω :=
  if ys.length = n then ys else List.replicate n none

def mergeOne (u : Ω → Ω → Ω) (x : Ω) (r : Option Ω) : Ω :=
  (r.map (u x)).getD x

def applyBatch (u : Ω → Ω → Ω) (xs : List Ω) (ys : Batch Ω) : List Ω :=
  List.zipWith (mergeOne u) xs (checked xs.length ys)

theorem checked_length (n : ℕ) (ys : Batch Ω) : (checked n ys).length = n := by grind [XAlgoAudit.Pipeline.checked]

theorem batch_length (u : Ω → Ω → Ω) (xs : List Ω) (ys : Batch Ω) :
    (applyBatch u xs ys).length = xs.length := by simp [applyBatch, checked_length]

theorem zip_errors (u : Ω → Ω → Ω) (xs : List Ω) :
    List.zipWith (mergeOne u) xs (List.replicate xs.length none) = xs := by induction xs <;> simp_all [List.replicate_succ, mergeOne]

theorem mismatch_atomic (u : Ω → Ω → Ω) (xs : List Ω) (ys : Batch Ω)
    (h : ys.length ≠ xs.length) : applyBatch u xs ys = xs := by simp_all [applyBatch, checked, zip_errors]

theorem failed_batch (u : Ω → Ω → Ω) (xs : List Ω) :
    applyBatch u xs (List.replicate xs.length none) = xs := by simp_all [applyBatch, checked, zip_errors]

theorem failed_slot (u : Ω → Ω → Ω) (xs : List Ω) (ys : Batch Ω) (i : ℕ) (x : Ω)
    (hx : xs[i]? = some x) (hy : ys[i]? = some none) :
    (applyBatch u xs ys)[i]? = some x := by by_cases e : ys.length = xs.length <;> simp_all [applyBatch, checked, zip_errors, List.getElem?_zipWith, mergeOne]

theorem positional_success (u : Ω → Ω → Ω) (xs : List Ω) (ys : Batch Ω) (i : ℕ) (x y : Ω)
    (h : ys.length = xs.length) (hx : xs[i]? = some x) (hy : ys[i]? = some (some y)) :
    (applyBatch u xs ys)[i]? = some (u x y) := by simp_all [applyBatch, checked, List.getElem?_zipWith, mergeOne]

def copyScore (x y : ℕ × ℕ) := (x.1, y.2)

theorem equal_length_crosswire :
    applyBatch copyScore [(1,0),(2,0)] [some (2,90),some (1,10)] = [(1,90),(2,10)] := by rfl

theorem unchecked_identity_replacement :
    applyBatch (fun _ y => y) [1,2] [some 2,some 1] = [2,1] := by rfl

theorem cache_hit_suppressed :
    applyBatch copyScore [(1,0),(2,0)] (if [some (2,9),some (3,7)].length = 1 then
      [some (1,8),some (2,9)] else List.replicate 2 none) = [(1,0),(2,0)] := by rfl

/-- Returning an error leaves the slice alone. Successful two-phase callbacks own the slice. -/
def twoPhase {V : Type*} (f : List Ω → V → List Ω) (xs : List Ω) (v : Option V) :=
  (v.map (f xs)).getD xs

theorem phase_failure {V : Type*} (f : List Ω → V → List Ω) (xs : List Ω) :
    twoPhase f xs none = xs := by rfl

theorem short_phase_partial_write :
    twoPhase (fun xs ys : List ℕ => List.zipWith (· + ·) xs ys ++ xs.drop ys.length)
      [10,20] (some [1]) = [11,20] := by rfl

abbrev Component (Ω : Type*) := (List Ω → Batch Ω) × (Ω → Ω → Ω)

def hydrate (hs : List (Component Ω)) (xs : List Ω) :=
  hs.foldl (fun acc h => applyBatch h.2 acc (h.1 xs)) xs

def pipelineScore (ss : List (Component Ω)) (xs : List Ω) :=
  ss.foldl (fun acc s => applyBatch s.2 acc (s.1 acc)) xs

def increment : Component ℕ := (fun xs => xs.map (fun x => some (x+1)), fun _ y => y)

theorem snapshot_vs_sequential (n : ℕ) :
    hydrate [increment,increment] [n] = [n+1] ∧ pipelineScore [increment,increment] [n] = [n+2] := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem scorer_suffix (a b : List (Component Ω)) (xs : List Ω) :
    pipelineScore (a ++ b) xs = pipelineScore b (pipelineScore a xs) := by fun_induction List.append a b <;> simp_all [XAlgoAudit.Pipeline.pipelineScore]

theorem failed_scorer_removable (a b : List (Component Ω)) (xs : List Ω) (u : Ω → Ω → Ω) :
    pipelineScore (a ++ (fun ys => List.replicate ys.length none, u) :: b) xs = pipelineScore (a ++ b) xs := by simp [pipelineScore, List.foldl_append, failed_batch]

theorem score_length (ss : List (Component Ω)) (xs : List Ω) :
    (pipelineScore ss xs).length = xs.length := by
      unfold pipelineScore
      induction ss generalizing xs <;> simp_all [batch_length]

theorem fetch_length (hs : List (Component Ω)) (xs acc : List Ω) :
    (hs.foldl (fun a h => applyBatch h.2 a (h.1 xs)) acc).length = acc.length := by induction hs generalizing acc <;> simp_all [batch_length]

theorem hydrate_length (hs : List (Component Ω)) (xs : List Ω) :
    (hydrate hs xs).length = xs.length := by simp [hydrate, fetch_length]

/-- Components may be stateful. Conservation is a contract on results, not a trait bound. -/
abbrev Split (Ω : Type*) := List Ω × List Ω
abbrev Stage (Ω : Type*) := List Ω → Split Ω

def partition (p : Ω → Bool) (xs : List Ω) : Split Ω :=
  (xs.filter p, xs.filter (fun x => !(p x)))

def Conserves (f : Stage Ω) : Prop := ∀ xs, ((f xs).1 ++ (f xs).2).Perm xs

def chain : List (Stage Ω) → Stage Ω
  | [], xs => (xs, [])
  | f :: fs, xs =>
    let r := f xs
    let s := chain fs r.1
    (s.1, r.2 ++ s.2)

theorem partition_conserves (p : Ω → Bool) : Conserves (partition p) := by
  intro
  apply List.filter_append_perm

theorem split_composition (xs kept gone next rest : List Ω)
    (h : (kept ++ gone).Perm xs) (g : (next ++ rest).Perm kept) :
    (next ++ (gone ++ rest)).Perm xs := by
      let := Classical.typeDecidableEq Ω
      simp only [List.perm_iff_count, List.count_append] at *
      intro a
      specialize h a
      specialize g a
      omega

theorem chain_conserves (fs : List (Stage Ω)) (h : ∀ f ∈ fs, Conserves f) :
    Conserves (chain fs) := by induction fs <;> simp_all only [List.forall_mem_cons, Conserves, chain, List.append_nil, List.Perm.refl] <;> grind [split_composition]

theorem chain_counts [DecidableEq Ω] (fs : List (Stage Ω)) (xs : List Ω)
    (h : ∀ f ∈ fs, Conserves f) (x : Ω) :
    (chain fs xs).1.count x + (chain fs xs).2.count x = xs.count x := by
      simp only [← List.count_append]
      apply List.Perm.count_eq
      apply chain_conserves; assumption

theorem chain_size (fs : List (Stage Ω)) (xs : List Ω) (h : ∀ f ∈ fs, Conserves f) :
    (chain fs xs).1.length + (chain fs xs).2.length = xs.length := by
      simp only [← List.length_append]
      apply List.Perm.length_eq
      apply chain_conserves; assumption

theorem arbitrary_trait_can_lose :
    chain [fun xs => (xs.take 1, [])] [3,3] = ([3],[]) := by rfl

theorem removal_order :
    chain [partition (· != 2), partition (· != 1)] [1,2,3,2] = ([3],[2,2,1]) := by rfl

def splitAtLimit (k : ℕ) (xs : List Ω) : Split Ω := (xs.take k, xs.drop k)

/-- Stable descending sort specification under a total transitive comparison. -/
def select (le : Ω → Ω → Bool) (k : ℕ) (xs : List Ω) : Split Ω :=
  splitAtLimit k (xs.mergeSort le)

theorem selector_conserves (le : Ω → Ω → Bool) (k : ℕ) : Conserves (select le k) := by
  unfold XAlgoAudit.Pipeline.Conserves at *
  intro xs
  simp [select, splitAtLimit]
  exact List.mergeSort_perm xs le

theorem selector_cardinality (le : Ω → Ω → Bool) (k : ℕ) (xs : List Ω) :
    (select le k xs).1.length = min k xs.length ∧
    (select le k xs).2.length = xs.length - k := by
      refine ⟨?_, ?_⟩
      · simp [select, splitAtLimit, List.length_mergeSort]
      · simp [select, splitAtLimit, List.length_mergeSort]

theorem ranking_order (le : Ω → Ω → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, (le a b || le b a) = true) (xs : List Ω) :
    (xs.mergeSort le).Pairwise (fun a b => le a b = true) := by apply List.pairwise_mergeSort <;> assumption

theorem cutoff_order (le : Ω → Ω → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, (le a b || le b a) = true) (xs : List Ω) (k : ℕ) :
    ∀ a ∈ (select le k xs).1, ∀ b ∈ (select le k xs).2, le a b = true := by
      intro x h b h1
      have sorted := ranking_order le trans total xs
      rw [← List.take_append_drop k (xs.mergeSort le), List.pairwise_append] at sorted
      simp only [select, splitAtLimit] at *
      grind

/-- None is NaN. Both signs of zero have numeric key zero. -/
def before (a b : Option ℤ) : Bool :=
  match a, b with
  | some x, some y => decide (y ≤ x)
  | _, _ => true

theorem nan_nontransitive (x y : ℤ) (h : x < y) :
    before (some x) none = true ∧ before none (some y) = true ∧
      before (some x) (some y) = false := by
        refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · rfl
          · simp_all [XAlgoAudit.Pipeline.before]

theorem nan_cutoff_witness :
    (before (some 1) none && before none (some 2)) = true ∧
    before (some 1) (some 2) = false := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

def indexedBefore (a b : ℤ × ℕ) := a.1 > b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem signed_zero_stable (i j : ℕ) (h : i < j) :
    indexedBefore (0,i) (0,j) ∧ ¬indexedBefore (0,j) (0,i) := by
      refine ⟨?_, ?_⟩
      · simp_all [XAlgoAudit.Pipeline.indexedBefore]
      · intro h1
        grind [XAlgoAudit.Pipeline.indexedBefore]

theorem finite_precedence (a b : ℤ × ℕ) (h : b.1 < a.1) :
    indexedBefore a b ∧ ¬indexedBefore b a := by
      refine ⟨?_, ?_⟩
      · simp_all [XAlgoAudit.Pipeline.indexedBefore]
      · intro h1
        grind [XAlgoAudit.Pipeline.indexedBefore]

/-- The selected prefix alone goes through the second hydration/filter pass.
The second output records post-filter removals, the third is for side effects. -/
def finish (hs : List (Component Ω)) (fs : List (Stage Ω)) (k : ℕ) (r : Split Ω) :=
  let t := chain fs (hydrate hs r.1)
  (t.1.take k, t.2, r.2 ++ t.1.drop k)

theorem result_cap (hs : List (Component Ω)) (fs : List (Stage Ω)) (k : ℕ) (r : Split Ω) :
    (finish hs fs k r).1.length ≤ k := by simp_all [XAlgoAudit.Pipeline.finish]

theorem post_accounting (hs : List (Component Ω)) (fs : List (Stage Ω)) (k : ℕ) (r : Split Ω)
    (h : ∀ f ∈ fs, Conserves f) :
    (finish hs fs k r).1.length + (finish hs fs k r).2.1.length +
      (finish hs fs k r).2.2.length = r.1.length + r.2.length := by
        simp only [finish, List.length_take, List.length_drop, List.length_append]
        have hsize := chain_size fs (hydrate hs r.1) h
        simp only [hydrate_length] at hsize
        omega

theorem no_backfill :
    finish [] [partition (· != 1)] 2 ([1,2],[3,4]) = ([2],[1],[3,4]) := by refine Prod.ext ?_ ?_ <;> [rfl; refine Prod.ext ?_ ?_ <;> rfl]

theorem overflow_to_side_effects :
    finish [increment] [partition (· != 3)] 1 ([1,2,3],[9]) = ([2],[3],[9,4]) := by refine Prod.ext ?_ ?_ <;> [rfl; refine Prod.ext ?_ ?_ <;> rfl]

/-- A missing outer result models a component that never returns a batch.
A returned vector of errors and a panic have different observable results. -/
def runBatch (u : Ω → Ω → Ω) (xs : List Ω) (response : Option (Batch Ω)) :=
  response.map (applyBatch u xs)

theorem unwind_vs_failure (u : Ω → Ω → Ω) (xs : List Ω) :
    runBatch u xs none ≠ runBatch u xs (some (List.replicate xs.length none)) := by
      intro h
      contradiction

theorem arbitrary_errors (u : Ω → Ω → Ω) (xs : List Ω) (n : ℕ) :
    applyBatch u xs (List.replicate n none) = xs := by by_cases e : n = xs.length <;> simp [applyBatch, checked, e, zip_errors]

theorem failed_hydrator_removable (a b : List (Component Ω)) (xs : List Ω) (u : Ω → Ω → Ω) :
    hydrate (a ++ (fun ys => List.replicate ys.length none, u) :: b) xs = hydrate (a ++ b) xs := by simp [hydrate, List.foldl_append, arbitrary_errors]

/-- On a successful aligned slot it is the updater that must preserve the key. -/
theorem key_preserved {Κ : Type*} (key : Ω → Κ) (u : Ω → Ω → Ω)
    (hu : ∀ x y, key (u x y) = key x) (xs : List Ω) (ys : Batch Ω) (i : ℕ) (x y : Ω)
    (h : ys.length = xs.length) (hx : xs[i]? = some x) (hy : ys[i]? = some (some y)) :
    ((applyBatch u xs ys)[i]?).map key = some (key x) := by simp [positional_success u xs ys i x y h hx hy, hu]

/-- Moving sources off a duplicate changes both full records, even with conserved IDs. -/
def mergeSources (a b : ℕ × List ℕ) := ((a.1, a.2 ++ b.2), (b.1, ([] : List ℕ)))

theorem metadata_not_conserved :
    let a := (10, [1])
    let b := (10, [2])
    let r := mergeSources a b
    [r.1.1,r.2.1] = [a.1,b.1] ∧ ¬[r.1,r.2].Perm [a,b] := by
      intro x b r
      refine ⟨?_, ?_⟩
      · rfl
      · intro h
        (have hmem := h.mem_iff (a := r.1); simp [r, x, b, mergeSources] at hmem)

/-- Enabled source results to the pre-finalize output. The fourth field holds
the initial filter's removals, kept distinct from post-selection removals. -/
def execute (sources : List (Option (List Ω))) (hs ss post : List (Component Ω))
    (fs after : List (Stage Ω)) (le : Ω → Ω → Bool) (k limit : ℕ) :=
  let r := chain fs (hydrate hs (collect sources))
  let s := select le k (pipelineScore ss r.1)
  let t := finish post after limit s
  (t.1, t.2.1, t.2.2, r.2)

theorem execute_accounting (sources : List (Option (List Ω))) (hs ss post : List (Component Ω))
    (fs after : List (Stage Ω)) (le : Ω → Ω → Bool) (k limit : ℕ)
    (hf : ∀ f ∈ fs, Conserves f) (ha : ∀ f ∈ after, Conserves f) :
    let r := execute sources hs ss post fs after le k limit
    r.1.length + r.2.1.length + r.2.2.1.length + r.2.2.2.length = (collect sources).length := by
      intro r
      simp only [r, execute, post_accounting post after limit _ ha]
      rw [← List.length_append, (selector_conserves le k _).length_eq, score_length, chain_size fs _ hf, hydrate_length]

end XAlgoAudit.Pipeline
