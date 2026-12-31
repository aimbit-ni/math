-- SPDX-License-Identifier: MIT
import XAlgoAudit.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.NormNum

namespace XAlgoAudit.Mixer

variable {Ω : Type*}

/-! Exact-real abstraction of the shared value model. The prefix is in descending
adjusted score order. In pre-scoreOffset mode it is in weighted order instead. -/
def multiplier (γ f : ℝ) (k : ℕ) := (1 - f) * γ ^ k + f

def byAuthor (γ f : ℝ) (prior : List ℕ) (author : ℕ) (s : ℝ) :=
  s * multiplier γ f (prior.count author)

theorem first_appearance (γ f s : ℝ) (prior : List ℕ) (a : ℕ) (h : a ∉ prior) :
    byAuthor γ f prior a s = s := by simp [byAuthor, multiplier, List.count_eq_zero_of_not_mem h]

theorem floor_bound (γ f : ℝ) (k : ℕ) (hg : 0 ≤ γ) (hf : f ≤ 1) :
    f ≤ multiplier γ f k := by
      unfold multiplier
      exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hf) (pow_nonneg hg _))

theorem positive_floor (γ f : ℝ) (k : ℕ) (hg : 0 ≤ γ) (hf : f ≤ 1) (hp : 0 < f) :
    0 < multiplier γ f k := by grind [floor_bound]

theorem zero_floor_positive (γ : ℝ) (k : ℕ) (hg : 0 < γ) :
    0 < multiplier γ 0 k := by
      simpa [multiplier] using pow_pos hg k

theorem decay_step (γ f : ℝ) (k : ℕ) :
    multiplier γ f k - multiplier γ f (k+1) = (1-f) * γ^k * (1-γ) := by simp [multiplier, pow_succ]; ring

theorem attenuation (γ f : ℝ) (k : ℕ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hf : f ≤ 1) :
    multiplier γ f (k+1) ≤ multiplier γ f k := by
      rw [← sub_nonneg, decay_step]
      repeat' first | apply mul_nonneg | apply sub_nonneg.mpr | apply pow_nonneg | assumption

theorem positive_deboost (γ f s : ℝ) (k : ℕ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hf : f ≤ 1) (hs : 0 ≤ s) :
    s * multiplier γ f (k+1) ≤ s * multiplier γ f k := by apply mul_le_mul_of_nonneg_left <;> first | assumption | apply attenuation <;> assumption

theorem negative_promotion (s m : ℝ) (hs : s < 0) (hm : m < 1) : s < s * m := by nlinarith

theorem inversion_threshold (a b m : ℝ) (hb : b < 0) :
    a < b * m ↔ m < a / b := by
      constructor
      · intro h
        rw [lt_div_iff_of_neg (by linarith)]; linarith
      · intro h
        (have := (lt_div_iff_of_neg (by linarith)).mp h; linarith)

theorem default_repeat_inversion :
    byAuthor (1/2) (1/4) [7] 7 (-5) > byAuthor (1/2) (1/4) [] 7 (-4) := by norm_num [byAuthor, multiplier]

theorem default_oon_inversion : (-5 : ℝ) * (3/4) > -4 := by norm_num

noncomputable def scoreOffset (s neg total : ℝ) :=
  if total = 0 then max s 0 else if s < 0 then (s + neg) / total * (1/1000) else s + 1/1000

theorem offset_negative_iff (s neg total : ℝ) (hs : s < 0) (ht : 0 < total) :
    scoreOffset s neg total < 0 ↔ s < -neg := by
      constructor
      · intro h
        (simp only [scoreOffset, if_neg ht.ne', if_pos hs, mul_neg_iff, div_neg_iff] at *; norm_num at *; grind)
      · intro h
        (simp only [scoreOffset, if_neg ht.ne', if_pos hs, mul_neg_iff, div_neg_iff] at *; norm_num at *; grind)

theorem centered_heads_negative :
    scoreOffset ((10 - 50) * (1/10)) 0 1 < 0 ∧ scoreOffset ((0 - 50) * (1/10)) 0 1 < 0 := by
      refine ⟨?_, ?_⟩
      · norm_num [scoreOffset]
      · norm_num [scoreOffset]

noncomputable def netPreScale (net m : ℝ) := if 0 ≤ net then m * net else net

theorem pre_offset_protection (s m₁ m₂ : ℝ) (hs : s < 0) :
    netPreScale s m₁ = s ∧ netPreScale s m₂ = s := by
      refine ⟨?_, ?_⟩
      · simp [netPreScale, hs.not_ge]
      · simp [netPreScale, hs.not_ge]

/-! Fixed query and clock. Subscriptions, mutes and bloom hits are resolved inputs. -/
inductive Visibility where
  | allow | interstitial | avoid | downrank | drop | tombstone | notEvaluated
  deriving DecidableEq

structure Post where
  id : ℕ
  author : ℕ
  rt : Option ℕ := none
  sourceAuthor : Option ℕ := none
  parent : Option ℕ := none
  quote : Option ℕ := none
  ancestors : List ℕ := []
  score : Option ℤ := none
  subscription : Option ℕ := none
  action : Option Visibility := none
  mutedText : Bool := false
  deriving DecidableEq

def original (p : Post) := p.rt.getD p.id
def originalAuthor (p : Post) := p.sourceAuthor.getD p.author
def root (p : Post) := p.ancestors.min?.getD (original p)
def related (p : Post) := [p.id] ++ p.rt.toList ++ p.parent.toList
def unseen (hit : ℕ → Bool) (p : Post) := !(related p).any hit
def notSelf (viewer : ℕ) (p : Post) := p.author != viewer
def subscribed (ids : List ℕ) (p : Post) := p.subscription.all (ids.contains ·)
def postVisible (p : Post) : Bool :=
  match p.action with
  | some .drop | some .tombstone | some .notEvaluated => false
  | _ => true

def allowed (viewer : ℕ) (subs : List ℕ) (hit : ℕ → Bool) (p : Post) :=
  notSelf viewer p && subscribed subs p && unseen hit p && !p.mutedText && postVisible p

theorem pointwise_idempotent (p : Ω → Bool) (xs : List Ω) :
    (xs.filter p).filter p = xs.filter p := by norm_num

theorem pointwise_commute (p q : Ω → Bool) (xs : List Ω) :
    (xs.filter p).filter q = (xs.filter q).filter p := by exact List.filter_comm q p xs

theorem policy_membership (viewer : ℕ) (subs : List ℕ) (hit : ℕ → Bool) (p : Post) (xs : List Post) :
    p ∈ xs.filter (allowed viewer subs hit) ↔ p ∈ xs ∧ notSelf viewer p ∧ subscribed subs p ∧
      unseen hit p ∧ p.mutedText = false ∧ postVisible p := by
        simp [allowed, and_assoc]

theorem related_exact (p : Post) (i : ℕ) :
    i ∈ related p ↔ i = p.id ∨ p.rt = some i ∨ p.parent = some i := by
      constructor
      · intro h
        (cases p; simp only [XAlgoAudit.Mixer.related] at *; grind)
      · intro h
        simp [related]
        assumption

theorem seen_served_fusion (xs : List Post) (seen served : ℕ → Bool) :
    (xs.filter (unseen seen)).filter (unseen served) =
      xs.filter (unseen (fun i => seen i || served i)) := by
        simp only [List.filter_filter]
        congr 1
        funext p
        simp [unseen]; grind

theorem quote_ancestor_excluded :
    unseen (· == 9) { id := 4, author := 2, quote := some 9, ancestors := [9] } = true ∧
    unseen (· == 9) { id := 4, author := 2, parent := some 9 } = false := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem missing_vs_unevaluated :
    postVisible { id := 4, author := 2 } = true ∧
    postVisible { id := 4, author := 2, action := some .notEvaluated } = false := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

def native : Post := { id := 10, author := 1, score := some 8 }
def repost : Post := { id := 20, author := 2, rt := some 10, sourceAuthor := some 1, score := some 3 }
def reply : Post := { id := 30, author := 3, ancestors := [21,10], score := some 9 }

theorem wrapper_vs_source :
    notSelf 1 repost = true ∧ originalAuthor repost = 1 ∧ original repost = native.id := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · rfl

theorem min_ancestor_key : root reply = root native ∧ original reply ≠ original native := by
  refine ⟨?_, ?_⟩
  · rfl
  · intro h
    contradiction

/-- Keys in first-occurrence order, ignoring the transfer of retrieval sources. -/
def firstKeys (keys : List ℕ) := keys.reverse.dedup.reverse

theorem dedup_idempotent (keys : List ℕ) : firstKeys (firstKeys keys) = firstKeys keys := by simp [firstKeys, List.dedup_idem]

theorem dedup_coverage (keys : List ℕ) (k : ℕ) : k ∈ firstKeys keys ↔ k ∈ keys := by
  constructor
  · intro h
    simp_all [XAlgoAudit.Mixer.firstKeys]
  · intro h
    simp [firstKeys]
    assumption

theorem dedup_unique (keys : List ℕ) : (firstKeys keys).Nodup := by simp [firstKeys, List.nodup_dedup]

def prefer (old new : Post) : Post :=
  if old.score.getD 0 < new.score.getD 0 then new else old

/-- Two-row specialization of the two one-pass deduplicators. -/
def pairPass (key : Post → ℕ) (resolve : Post → Post → Post) : List Post → List Post
  | [x,y] => if key x = key y then [resolve x y] else [x,y]
  | xs => xs

def rtPass := pairPass original (fun x _ => x)
def convoPass := pairPass root prefer

theorem different_keys_survive :
    firstKeys ([repost,native].map Post.id) = [20,10] ∧ rtPass [repost,native] = [repost] := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem retweet_order_matters :
    (rtPass [repost,native]).filter (notSelf 2) = [] ∧
    rtPass ([repost,native].filter (notSelf 2)) = [native] := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem conversation_order_matters :
    (convoPass [native,reply]).filter (notSelf 3) = [] ∧
    convoPass ([native,reply].filter (notSelf 3)) = [native] := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem competing_dedup :
    convoPass (rtPass [repost,native]) = [repost] ∧ rtPass (convoPass [repost,native]) = [native] := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem conversation_tie (x y : Post) (h : x.score = y.score) : prefer x y = x := by
  simp [prefer, h]

theorem missing_beats_negative :
    (prefer { native with score := some (-1) } { reply with score := none }).id = 30 := by rfl

def followingKeep (keptIds : List ℕ) (ps : List Post) := ps.filter (fun p => keptIds.contains p.id)

theorem following_duplicate_reappears :
    (followingKeep [20] [repost,repost]).map Post.id = [20,20] := by rfl

def ageOK (now limit : ℕ) (created : Option ℕ) : Bool :=
  created.any (fun t => decide (t ≤ now ∧ now - t ≤ limit))

def snowTime (id : ℕ) := 1288834974657 + id / 4194304

theorem age_window (now limit t : ℕ) : ageOK now limit (some t) ↔ t ≤ now ∧ now ≤ t + limit := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simp_all [XAlgoAudit.Mixer.ageOK]
    · fun_induction Nat.add t limit <;> simp_all [XAlgoAudit.Mixer.ageOK]
      · rename_i x
        obtain ⟨ha, hb⟩ := h
        omega
      · rename_i x b
        obtain ⟨ha, hb⟩ := h
        omega
  · intro h
    obtain ⟨ha, hb⟩ := h
    simp [ageOK]; omega

theorem future_rejected (now limit t : ℕ) (h : now < t) : ageOK now limit (some t) = false := by simp [ageOK]; omega

theorem snowflake_low_bits (ms low : ℕ) (h : low < 4194304) :
    snowTime (ms * 4194304 + low) = 1288834974657 + ms := by
      unfold snowTime
      omega

theorem age_boundary (t n : ℕ) :
    ageOK (t+n) n (some t) = true ∧ ageOK (t+n+1) n (some t) = false := by
      refine ⟨?_, ?_⟩
      · simp [ageOK]; omega
      · simp [ageOK]; omega

/-! Ad gaps are organic indices. Following uses conversation units instead. -/
def safeMinimum (ideal actual requested : ℕ) := max (ideal + (requested + 1) / 2) (actual + 2)

theorem safe_separation (ideal actual requested gap : ℕ)
    (h : safeMinimum ideal actual requested ≤ gap) :
    actual + 2 ≤ gap ∧ ideal + (requested + 1) / 2 ≤ gap := by
      refine ⟨?_, ?_⟩
      · simp_all [XAlgoAudit.Mixer.safeMinimum]
      · simp_all [XAlgoAudit.Mixer.safeMinimum]

theorem delayed_gap_compression : safeMinimum 1 6 8 = 8 ∧ 8 - 6 < (8+1)/2 := by
  refine ⟨?_, ?_⟩
  · rfl
  · omega

def followingStart (first spacing : ℕ) := min (max first 1) spacing

theorem first_slot_bounds (first spacing : ℕ) (h : 0 < spacing) :
    1 ≤ followingStart first spacing ∧ followingStart first spacing ≤ spacing := by
      refine ⟨?_, ?_⟩
      · (unfold followingStart; omega)
      · (unfold followingStart; omega)

theorem first_opening (first spacing units : ℕ) (h : 0 < spacing) :
    spacing ≤ spacing - followingStart first spacing + units ↔ followingStart first spacing ≤ units := by
      constructor
      · intro h1
        (unfold followingStart at *; omega)
      · intro h1
        omega

def nextGap (spacing gap : ℕ) (eligible hasNext : Bool) :=
  if spacing ≤ gap+1 ∧ eligible ∧ hasNext then 0 else gap+1

theorem following_spacing (s g : ℕ) (ok more : Bool) :
    nextGap s g ok more = 0 ↔ s ≤ g+1 ∧ ok ∧ more := by
      simp [nextGap]

theorem time_gap_exit (minGap between : ℕ) (h : ¬ (0 < minGap ∧ between + 1 < minGap)) :
    minGap ≤ between + 1 := by omega

def pageCapacity (s n limit : ℕ) :=
  if n < 2 ∨ limit < 3 ∨ s = 0 then 0 else min ((n-2)/s+1) ((limit-2+s)/(s+1))

theorem page_capacity_boundary : pageCapacity 3 5 6 = 1 ∧ pageCapacity 3 5 7 = 2 := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

theorem spacing_overflow : ((2147483647 : Int32) - (-2147483648)).toInt = -1 := by rfl

end XAlgoAudit.Mixer

namespace XAlgoAudit.Thunder

variable {Ω : Type*}

def admitted (now retention created : ℤ) := created ≤ now+5 ∧ now-created ≤ retention
abbrev expired (now retention created : ℕ) := now - created > retention

theorem retention_equivalence (now retention created : ℕ) (h : created ≤ now+5) :
    admitted now retention created ↔ ¬expired now retention created := by
      constructor
      · intro h1 h2
        grind [XAlgoAudit.Thunder.admitted]
      · intro h1
        (unfold admitted at *; omega)

theorem skew_boundary (now r : ℤ) (hr : 0 ≤ r) :
    admitted now r (now+5) ∧ ¬admitted now r (now+6) := by
      refine ⟨?_, ?_⟩
      · (unfold admitted at *; omega)
      · intro h
        simp_all [XAlgoAudit.Thunder.admitted]

theorem trim_boundary (now r t : ℕ) (h : t+r = now) :
    ¬expired now r t ∧ expired (now+1) r t := by
      refine ⟨?_, ?_⟩
      · intro h1
        subst h
        norm_num at *
      · subst h
        (unfold expired; omega)

def trim (now r cap : ℕ) (ts : List ℕ) :=
  (ts.drop (ts.length - cap)).dropWhile (fun t => decide (expired now r t))

theorem trim_cap (now r cap : ℕ) (ts : List ℕ) : (trim now r cap ts).length ≤ cap := by
  unfold trim
  apply le_trans (List.dropWhile_sublist _).length_le
  simp
  omega

theorem trim_out_of_order : trim 100 10 5 [95,70] = [95,70] ∧ expired 100 10 70 := by
  refine ⟨?_, ?_⟩
  · rfl
  · norm_num

theorem trim_sorted_example : trim 100 10 5 [70,89,90,95,101] = [90,95,101] := by rfl

def original (reply retweet : Bool) := !reply && !retweet
def video (reply retweet own sourceEligible : Bool) := !reply && (own || (retweet && sourceEligible))

theorem secondary_exact (reply retweet : Bool) : original reply retweet = false ↔ reply ∨ retweet := by
  cases reply <;> cases retweet <;> decide

theorem video_excludes_replies (rt own src : Bool) : video true rt own src = false := by rfl

theorem inherited_video (rt src : Bool) : video false rt false src = true ↔ rt ∧ src := by
  simp [video]

/-- Unsorted initialization removes the arrival-order prefix before the final sort. -/
def pushFIFO (cap : ℕ) (xs : List Ω) (x : Ω) := xs.drop (xs.length + 1 - cap) ++ [x]

theorem fifo_size (cap : ℕ) (h : 0 < cap) (xs : List Ω) (x : Ω) :
    (pushFIFO cap xs x).length = min cap (xs.length+1) := by
      simp [pushFIFO]
      omega

theorem startup_loses_newer :
    pushFIFO 2 [20,30] 10 = [30,10] ∧ (10 : ℕ) < 20 := by
      refine ⟨?_, ?_⟩
      · rfl
      · omega

structure Row where
  author : ℕ
  time : ℕ
  reply : Bool
  deriving DecidableEq

/-- Projection for one ID. The first entry is the current map value, the
second records the author, timestamp and class at the initial index write. -/
def insert (state : Option Row × Option Row) (p : Row) :=
  (some p, if state.1.isSome then state.2 else some p)

theorem overwrite_keeps_stale_key (p q : Row) :
    insert (insert (none,none) p) q = (some q,some p) := by refine Prod.ext ?_ ?_ <;> rfl

theorem wrong_author (p q : Row) (h : p.author ≠ q.author) :
    (insert (insert (none,none) p) q).1.map Row.author ≠
    (insert (insert (none,none) p) q).2.map Row.author := by
      intro h1
      cases p
      cases q
      simp only [XAlgoAudit.Thunder.insert] at *
      grind

def scan (live : ℕ → Bool) (revIds : List ℕ) := (revIds.take 500).filter live

theorem scan_starvation :
    scan (· == 1) (List.replicate 500 0 ++ [1]) = [] := by grind [XAlgoAudit.Thunder.scan]

def evict (ids : List ℕ) (live : List ℕ) := live.filter (fun i => !(ids.contains i))

theorem video_index_dangling :
    let vids := [1]
    let live := evict [1] [1,2,3]
    vids.filter (live.contains ·) = [] ∧ vids ≠ [] := by
      intro vids live
      refine ⟨?_, ?_⟩
      · rfl
      · intro h
        contradiction

/-- The expiry test can stop at the first fresh item only in ordered queues. -/
theorem ordered_suffix_fresh (now r : ℕ) (ts : List ℕ) (h : ts.Pairwise (· ≤ ·))
    (t : ℕ) (ht : t ∈ ts.dropWhile (fun x => decide (expired now r x))) :
    ¬expired now r t := by
      intro h1
      induction ts <;> simp_all only [List.dropWhile_nil, List.not_mem_nil, List.pairwise_cons, List.dropWhile_cons, decide_eq_true_eq]; split at ht <;> simp_all [expired]; grind

theorem trim_retention (now r cap : ℕ) (ts : List ℕ) (h : ts.Pairwise (· ≤ ·))
    (t : ℕ) (ht : t ∈ trim now r cap ts) : now ≤ t + r := by
      unfold trim at ht
      have hf := ordered_suffix_fresh now r _ h.drop t ht
      unfold expired at hf
      omega

/-- Projection of a deletion onto the rejection set and the special queue at key zero. -/
def clearStore (deleted _queue : List ℕ) : List ℕ × List ℕ := (deleted, [])

def replayAllowed (s : List ℕ × List ℕ) (id : ℕ) := !(s.1.contains id)

theorem clear_orphans_delete (deleted queue : List ℕ) (id : ℕ) (h : id ∈ deleted) :
    replayAllowed (clearStore deleted queue) id = false ∧ id ∉ (clearStore deleted queue).2 := by
      refine ⟨?_, ?_⟩
      · simp_all [replayAllowed, clearStore]
      · intro h1
        contradiction

/-- Expired queue entries release their IDs unconditionally, even if a later
entry for the same ID remains in the queue. Times here are nonnegative seconds. -/
def expireDeletes (now r : ℕ) (deleted : List ℕ) (events : List (ℕ × ℕ)) :=
  let old := events.takeWhile (fun e => decide (expired now r e.2))
  let rest := events.dropWhile (fun e => decide (expired now r e.2))
  (evict (old.map Prod.fst) deleted, rest.map Prod.fst)

theorem duplicate_delete_release :
    let s := expireDeletes 300 100 [1] [(1,100),(1,300)]
    replayAllowed s 1 = true ∧ s.2 = [1] := by
      intro s
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

end XAlgoAudit.Thunder

namespace XAlgoAudit.Mixer

/-- Following counts complete organic units from a reset, including the unit
immediately before the next ad. Blocked openings increment the counter. -/
def blockedRun (spacing : ℕ) (units : List Bool) :=
  units.foldl (fun g hasNext => nextGap spacing g false hasNext) 0

theorem following_run (s : ℕ) (units : List Bool) :
    nextGap s (blockedRun s units) true true = 0 ↔ s ≤ units.length + 1 := by
      constructor
      · intro h
        simp [blockedRun, nextGap] at *; grind
      · intro h
        simp [blockedRun, nextGap] at *; grind

/-- No-ad early return in Following bypasses the blender's own page limit. -/
def followingFallback {Ω : Type*} (posts : List Ω) (ads units minPosts spacing limit : ℕ)
    (mixed : List Ω) :=
  if ads = 0 ∨ units < minPosts ∨ spacing < 1 then posts else mixed.take limit

theorem fallback_over_cap {Ω : Type*} (posts mixed : List Ω) (units minimum spacing limit : ℕ)
    (h : limit < posts.length) :
    limit < (followingFallback posts 0 units minimum spacing limit mixed).length := by assumption

/-- For an above-side repair with the donor below the ad, the removed
organic is inserted at the ad's old index. None denotes an ad. -/
def moveAbove (items : List (Option ℕ)) (ad donor : ℕ) :=
  match items[donor]? with
  | none => items
  | some p => (items.eraseIdx donor).insertIdx ad p

theorem adjacency_shrinks_gap :
    moveAbove [some 1,none,some 2,some 3,some 4,none,some 5] 1 3 =
      [some 1,some 3,none,some 2,some 4,none,some 5] := by rfl

end XAlgoAudit.Mixer
