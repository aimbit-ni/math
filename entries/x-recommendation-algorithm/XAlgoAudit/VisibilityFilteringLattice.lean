-- SPDX-License-Identifier: MIT
import XAlgoAudit.Basic
import Mathlib.Data.List.Basic

/-! Visibility at the rule, endpoint and client boundaries.
The ordered keys are severities. Equal keys can have different effects.
The fold input consists of enabled rules with truth and contribution resolved. -/
namespace XAlgoAudit.Visibility

inductive Kind where
  | appeal | drop | tomb | fosSoft | fosInterstitial | label | media | soft | limit
  deriving DecidableEq, Repr

def severity : Kind → ℕ
  | .appeal => 18
  | .drop => 17
  | .tomb => 16
  | .fosSoft | .fosInterstitial => 13
  | .label => 11
  | .media => 10
  | .soft => 8
  | .limit => 6

/-- Stable descending sort retains the earlier rule on a tie. -/
def first (a b : Kind) := if severity a < severity b then b else a

theorem winner_rank (a b : Kind) :
    severity (first a b) = max (severity a) (severity b) := by
      unfold XAlgoAudit.Visibility.first
      split <;> omega

theorem stable_associative (a b c : Kind) :
    first (first a b) c = first a (first b c) := by grind [XAlgoAudit.Visibility.first]

theorem stable_tie (a b : Kind) (h : severity a = severity b) :
    first a b = a ∧ first b a = b := by
      refine ⟨?_, ?_⟩
      · simp_all [XAlgoAudit.Visibility.first]
      · simp_all [XAlgoAudit.Visibility.first]

theorem distinct_tied_notices :
    severity .fosSoft = severity .fosInterstitial ∧
    first .fosSoft .fosInterstitial ≠ first .fosInterstitial .fosSoft := by
      refine ⟨?_, ?_⟩
      · rfl
      · intro h
        contradiction

theorem rank_absorption (a b : Kind) :
    min (severity a) (severity (first a b)) = severity a := by grind [XAlgoAudit.Visibility.severity, XAlgoAudit.Visibility.first]

theorem rank_join_le (a b c : Kind) :
    severity (first a b) ≤ severity c ↔
      severity a ≤ severity c ∧ severity b ≤ severity c := by
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · grind [XAlgoAudit.Visibility.winner_rank]
          · grind [XAlgoAudit.Visibility.winner_rank]
        · intro h
          obtain ⟨ha, hb⟩ := h
          grind [XAlgoAudit.Visibility.winner_rank]

structure Slots where
  label : Bool
  media : Bool
  limits : List ℕ
  deriving DecidableEq

def addReason (r : ℕ) (rs : List ℕ) := if r ∈ rs then rs else rs ++ [r]

theorem reason_union (r k : ℕ) (rs : List ℕ) :
    k ∈ addReason r rs ↔ k ∈ rs ∨ k = r := by
      constructor
      · intro h
        (simp only [XAlgoAudit.Visibility.addReason] at *; split_ifs at * <;> grind)
      · intro h
        (simp only [XAlgoAudit.Visibility.addReason] at *; split_ifs at * <;> grind)

theorem repeat_reason (r : ℕ) (rs : List ℕ) :
    addReason r (addReason r rs) = addReason r rs := by grind [XAlgoAudit.Visibility.addReason]

theorem reason_priority (r k : ℕ) (rs : List ℕ) :
    (addReason r (k :: rs)).head? = some k := by grind [XAlgoAudit.Visibility.addReason]

inductive Verdict where
  | withheld (tombstone : Bool)
  | notice (kind : Kind)
  | shown (slots : Slots)
  deriving DecidableEq

structure Rule where
  kind : Kind
  fires : Bool
  reason : ℕ

/-- Once a terminal is reached the remaining list is never examined. -/
def evaluate (s : Slots) : List Rule → Verdict
  | [] => .shown s
  | r :: rs =>
    if !r.fires then evaluate s rs else
    match r.kind with
    | .drop => .withheld false
    | .tomb => .withheld true
    | .label => evaluate {s with label := true} rs
    | .media => evaluate {s with media := true} rs
    | .limit => evaluate {s with limits := addReason r.reason s.limits} rs
    | .soft => if s.label || s.media then evaluate s rs else .notice .soft
    | k => .notice k

theorem dropping_cut (s : Slots) (r : ℕ) (xs ys : List Rule) :
    evaluate s (⟨.drop,true,r⟩ :: xs) = evaluate s (⟨.drop,true,r⟩ :: ys) ∧
    evaluate s (⟨.drop,true,r⟩ :: xs) = .withheld false := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem suppressed_soft (s : Slots) (r : ℕ) (rs : List Rule)
    (h : s.label = true ∨ s.media = true) :
    evaluate s (⟨.soft,true,r⟩ :: rs) = evaluate s rs := by induction rs generalizing s <;> simp_all [XAlgoAudit.Visibility.evaluate]

theorem inactive_skip (s : Slots) (k : Kind) (n : ℕ) (rs : List Rule) :
    evaluate s (⟨k,false,n⟩ :: rs) = evaluate s rs := by rfl

theorem slots_commute (s : Slots) (a b : ℕ) (rs : List Rule) :
    evaluate s (⟨.label,true,a⟩ :: ⟨.media,true,b⟩ :: rs) =
    evaluate s (⟨.media,true,b⟩ :: ⟨.label,true,a⟩ :: rs) := by rfl

theorem tied_order_observable (s : Slots) (n : ℕ) (rs : List Rule) :
    evaluate s (⟨.fosSoft,true,n⟩ :: ⟨.fosInterstitial,true,n⟩ :: rs) ≠
    evaluate s (⟨.fosInterstitial,true,n⟩ :: ⟨.fosSoft,true,n⟩ :: rs) := by
      intro h
      fun_induction XAlgoAudit.Visibility.evaluate s ({ kind := XAlgoAudit.Visibility.Kind.fosSoft, fires := Bool.true, reason := n } :: { kind := XAlgoAudit.Visibility.Kind.fosInterstitial, fires := Bool.true, reason := n } :: rs) generalizing n rs <;> try grind [XAlgoAudit.Visibility.evaluate, XAlgoAudit.Visibility.addReason]

/-- Client action space. The coarse server projection uses only three constructors. -/
inductive Action where
  | notEvaluated | allow | drop | interstitial | downrank | tombstone | avoid
  deriving DecidableEq

def coarse : Verdict → Action
  | .withheld _ => .drop
  | .notice _ => .allow
  | .shown s => if s.media then .interstitial else .allow

inductive Answer where
  | allow | drop | notFound | failed
  deriving DecidableEq

inductive Evaluation where
  | judged (partialResult defaults : Bool) (v : Verdict)
  | missingAuthor | missingPost | deleted | failed
  deriving DecidableEq

def home : Evaluation → Action
  | .judged _ _ v => coarse v
  | _ => .drop

def binary : Verdict → Answer
  | .withheld _ => .drop
  | _ => .allow

def search : Evaluation → Answer
  | .judged false _ v => binary v
  | .missingAuthor => .drop
  | .missingPost | .deleted => .notFound
  | _ => .failed

def notification : Evaluation → Answer
  | .judged _ false v => binary v
  | .missingAuthor | .missingPost | .deleted => .drop
  | _ => .failed

theorem judged_agreement (v : Verdict) :
    search (.judged false false v) = notification (.judged false false v) := by rfl

theorem failed_lookups :
    home .failed = .drop ∧ notification .failed = .failed ∧ search .failed = .failed ∧
    search .missingPost = .notFound ∧ notification .missingPost = .drop := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · rfl
          · refine ⟨?_, ?_⟩
            · rfl
            · rfl

theorem partial_contract (v : Verdict) :
    search (.judged true false v) = .failed ∧
    notification (.judged true false v) = binary v ∧ home (.judged true false v) = coarse v := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · rfl

theorem defaults_contract (v : Verdict) :
    notification (.judged false true v) = .failed ∧
    search (.judged false true v) = binary v := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem shown_media (s : Slots) (h : s.media = true) :
    home (.judged false false (.shown s)) = .interstitial ∧
    search (.judged false false (.shown s)) = .allow := by
      refine ⟨?_, ?_⟩
      · simp_all [XAlgoAudit.Visibility.home, XAlgoAudit.Visibility.coarse]
      · rfl

theorem both_withheld (t p d : Bool) :
    home (.judged p d (.withheld t)) = .drop ∧
    notification (.judged p false (.withheld t)) = .drop ∧
    search (.judged false d (.withheld t)) = .drop := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · rfl

/-- Projection of the deletion policy after resolving the level. -/
inductive DeletionPolicy where
  | all | bounceAndQuoted | never
  deriving DecidableEq

def deletedTombstone (p : DeletionPolicy) (bounce inner : Bool) : Bool :=
  match p with
  | .all => true
  | .never => false
  | .bounceAndQuoted => bounce || inner

theorem placement_difference (bounce : Bool) :
    deletedTombstone .bounceAndQuoted bounce true ≠
      deletedTombstone .bounceAndQuoted bounce false ↔ bounce = false := by
        constructor
        · intro h
          cases bounce <;> simp_all [XAlgoAudit.Visibility.deletedTombstone]
        · intro h h1
          subst h
          contradiction

/-- Outer option records presence of a limited-engagement object.
Its inner option is the object's policy. -/
def graphqlPolicy {Ω : Type*} (explicit : Option (Option Ω)) (nested : Option Ω) :=
  explicit.getD nested

theorem policy_precedence (Ω : Type*) (x y : Ω) :
    graphqlPolicy (some (some x)) (some y) = some x ∧
    graphqlPolicy (some none) (some y) = none ∧
    graphqlPolicy none (some y) = some y := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · rfl

def acceptsState (bytes consumed : ℕ) (failed unevaluated : Bool) : Prop :=
  bytes ≤ 65536 ∧ consumed = bytes ∧ failed = false ∧ unevaluated = false

theorem trailing_rejected (n k : ℕ) (f u : Bool) (h : 0 < k) :
    ¬ acceptsState (n + k) n f u := by
      intro h1
      have h1_2 := h1.right.left
      omega

theorem state_size_boundary (n : ℕ) :
    acceptsState n n false false ↔ n < 65537 := by
      constructor
      · intro h
        grind [XAlgoAudit.Visibility.acceptsState]
      · intro h
        grind [XAlgoAudit.Visibility.acceptsState]

/-- Pairing consumes the head only when the judged key matches. -/
def pairHead (key : Option ℕ) (pending : List ℕ) : Option ℕ × List ℕ :=
  if key.isSome && key == pending.head? then (key, pending.tail) else (none, pending)

theorem unmatched_preserves (a b : ℕ) (rs : List ℕ) (h : a ≠ b) :
    pairHead (some a) (b :: rs) = (none, b :: rs) := by simp_all [XAlgoAudit.Visibility.pairHead]

theorem duplicate_pairing (k : ℕ) (rs : List ℕ) :
    pairHead (some k) (k :: k :: rs) = (some k, k :: rs) ∧
    pairHead none (k :: rs) = (none, k :: rs) := by
      refine ⟨?_, ?_⟩
      · simp_all [XAlgoAudit.Visibility.pairHead]
      · refine Prod.ext ?_ ?_ <;> rfl

/-- In the large-group branch, each chunk carries one outer and at most 49 quotes. -/
def attach (outer : ℕ) (parts : List (List ℕ)) := parts.map (fun xs => outer :: xs)

theorem attach_coverage (outer : ℕ) (parts : List (List ℕ)) (xs : List ℕ)
    (h : xs ∈ parts) : outer :: xs ∈ attach outer parts := by simp_all [XAlgoAudit.Visibility.attach]

theorem quote_capacity (outer : ℕ) (xs : List ℕ) :
    (outer :: xs).length ≤ 50 ↔ xs.length ≤ 49 := by
      constructor
      · intro h
        grind (splits := 4) (ematch := 3)
      · intro h
        grind (splits := 4) (ematch := 3)

theorem split_count (n : ℕ) (h : 50 ≤ n) :
    2 ≤ (n + 48) / 49 ∧ n ≤ 49 * ((n + 48) / 49) ∧
    49 * ((n + 48) / 49) < n + 49 := by
      refine ⟨?_, ?_⟩
      · omega
      · refine ⟨?_, ?_⟩
        · omega
        · omega

/-- Nanoseconds. A comparison with any representable deadline gives
the same early-cancel result before and after saturation. -/
def capNs : ℕ := 31536000000000000
def budget (requested defaultNs : ℕ) :=
  min (if requested = 0 then defaultNs else requested) capNs

def early (elapsed deadline : ℕ) : Prop := elapsed + 5000000 < deadline

theorem saturation_irrelevant (elapsed deadline top : ℕ) (h : deadline ≤ top) :
    min (elapsed + 5000000) top < deadline ↔ early elapsed deadline := by
      constructor
      · intro h1
        (unfold XAlgoAudit.Visibility.early at *; omega)
      · intro h1
        (unfold XAlgoAudit.Visibility.early at *; omega)

theorem cancellation_boundary (t d : ℕ) :
    early t d ↔ 5000000 < d - t := by
      constructor
      · intro h
        grind [XAlgoAudit.Visibility.early]
      · intro h
        fun_induction Nat.sub d t <;> simp_all [XAlgoAudit.Visibility.early]
        rename_i x b h1
        omega

theorem success_vs_cancellation (t d : ℕ) (h : early t d) :
    t ≤ d ∧ ¬ d < t := by
      refine ⟨?_, ?_⟩
      · grind [XAlgoAudit.Visibility.early]
      · intro h1
        grind [XAlgoAudit.Visibility.early]

theorem capped_request (r d : ℕ) (h : r ≠ 0) :
    budget r d ≤ r ∧ budget r d ≤ capNs := by
      refine ⟨?_, ?_⟩
      · simp_all [XAlgoAudit.Visibility.budget]
      · simp_all [XAlgoAudit.Visibility.budget]

theorem default_at_zero (d : ℕ) :
    budget 0 d = d ↔ d ≤ capNs := by
      constructor
      · intro h
        simp_all [XAlgoAudit.Visibility.capNs, XAlgoAudit.Visibility.budget]
      · intro h
        simp_all [XAlgoAudit.Visibility.budget, XAlgoAudit.Visibility.capNs]

theorem local_remaining (r d setup : ℕ) :
    budget r d - setup + min setup (budget r d) = budget r d := by omega

theorem deadline_exhaustion (r d setup : ℕ) :
    budget r d - setup = 0 ↔ budget r d ≤ setup := by
      constructor
      · intro h
        omega
      · intro h
        omega

/-- Counts for one label and day. Scala compares carried first, then removed.
Natural counts model nonnegative values whose sums fit Long. -/
structure Counts where
  carried : ℕ
  removed : ℕ
  deriving DecidableEq

def best (a b : Counts) : Counts :=
  if a.carried < b.carried ∨ (a.carried = b.carried ∧ a.removed < b.removed)
  then b else a

def total (days : List Counts) := (days.map Counts.carried).sum

theorem daily_max (a b : Counts) :
    (best a b).carried = max a.carried b.carried := by
      cases a
      cases b
      simp only [XAlgoAudit.Visibility.best] at *
      grind

theorem secondary_max (a b : Counts) (h : a.carried = b.carried) :
    (best a b).removed = max a.removed b.removed := by
      cases a
      cases b
      simp only [XAlgoAudit.Visibility.best] at *
      grind

theorem daily_duplicate (a : Counts) (ds : List Counts) :
    total (best a a :: ds) = a.carried + total ds := by
      cases a
      simp only [XAlgoAudit.Visibility.total, XAlgoAudit.Visibility.best] at *
      grind

theorem monthly_append (xs ys : List Counts) :
    total (xs ++ ys) = total xs + total ys := by
      fun_induction List.append xs ys <;> simp_all [XAlgoAudit.Visibility.total]
      rename_i x as bs
      omega

theorem distinct_reducers :
    best ⟨4,0⟩ ⟨3,9⟩ = ⟨4,0⟩ ∧ total [⟨4,0⟩,⟨3,9⟩] = 7 := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

/-- For a usable header the server subtracts 5 ms, saturating at zero.
Missing or unrepresentable deadlines select the one-second fallback. -/
def hydrationNs (usable : Option ℕ) := usable.getD 1000000000 - 5000000

theorem header_allowance (n : ℕ) :
    hydrationNs (some n) + min n 5000000 = n := by apply Nat.sub_add_min_cancel

theorem header_fallback (n : ℕ) :
    hydrationNs (some n) ≤ hydrationNs none ↔ n ≤ 1000000000 := by
      constructor
      · intro h
        (change n - 5000000 ≤ 995000000 at h; omega)
      · intro h
        (change n - 5000000 ≤ 995000000; omega)

theorem header_early (n t : ℕ) :
    t < hydrationNs (some n) ↔ early t n := by
      constructor
      · intro h
        (change t < n - 5000000 at h; unfold XAlgoAudit.Visibility.early; omega)
      · intro h
        (change t < n - 5000000; unfold XAlgoAudit.Visibility.early at h; omega)

inductive Level where
  | timelineHome | homeHydration | promotedHydration | detail | focal | reply
  deriving DecidableEq

def deletion : Level → DeletionPolicy
  | .reply => .all
  | .focal => .bounceAndQuoted
  | _ => .never

inductive QuoteMode where
  | skip | judge | withPass
  deriving DecidableEq

def mode : Level → QuoteMode
  | .timelineHome => .skip
  | .promotedHydration => .judge
  | _ => .withPass

theorem focal_reply (b q : Bool) :
    deletedTombstone (deletion .focal) b q = deletedTombstone (deletion .reply) b q ↔
      b = true ∨ q = true := by
        constructor
        · intro h
          simp_all [XAlgoAudit.Visibility.deletion, XAlgoAudit.Visibility.deletedTombstone]
        · intro h
          simp_all [XAlgoAudit.Visibility.deletion, XAlgoAudit.Visibility.deletedTombstone]

theorem home_variants (b q : Bool) :
    mode .timelineHome ≠ mode .homeHydration ∧ mode .homeHydration ≠ mode .promotedHydration ∧
    deletedTombstone (deletion .homeHydration) b q = false := by
      refine ⟨?_, ?_⟩
      · intro h
        contradiction
      · refine ⟨?_, ?_⟩
        · intro h
          contradiction
        · rfl

/-- Author results carry the precomputed lookup in the level's rerender table. -/
inductive AuthorResult where
  | absent | missing | partialOrFailed | shown | mappedDrop | unmappedDrop
  deriving DecidableEq

inductive Pass where
  | outerAbsent | outerWithheld | unquoted | innerUnresolved | failedOpen
  | notRerendered | dropped | passed
  deriving DecidableEq

def judge : AuthorResult → Pass
  | .shown => .passed
  | .mappedDrop => .dropped
  | .unmappedDrop => .notRerendered
  | _ => .failedOpen

def quotePass (outer : Option Bool) (unquoted : Bool) (inner : Evaluation)
    (author : AuthorResult) : Pass :=
  match outer with
  | none => .outerAbsent
  | some false => .outerWithheld
  | some true =>
    if unquoted then .unquoted else
    match inner with
    | .judged .. => judge author
    | .failed => .innerUnresolved
    | .deleted | .missingAuthor | .missingPost =>
      match author with
      | .mappedDrop | .partialOrFailed => judge author
      | _ => .innerUnresolved

inductive Rendering where
  | omitted | rerendered | served
  deriving DecidableEq

def render : Pass → Rendering
  | .outerWithheld => .omitted
  | .dropped => .rerendered
  | _ => .served

theorem outer_priority (i : Evaluation) (a : AuthorResult) (u : Bool) :
    render (quotePass (some false) u i a) = .omitted ∧
    quotePass none u i a = .outerAbsent := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem quote_identity_check (i : Evaluation) (a : AuthorResult) :
    quotePass (some true) true i a = .unquoted ∧
    render (quotePass (some true) true i a) = .served := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem author_maps_drop (p d : Bool) (v : Verdict) (a : AuthorResult) :
    render (quotePass (some true) false (.judged p d v) a) = .rerendered ↔
      a = .mappedDrop := by
        constructor
        · intro h
          cases a <;> simp_all [XAlgoAudit.Visibility.render, XAlgoAudit.Visibility.judge, XAlgoAudit.Visibility.quotePass]
        · intro h
          subst h
          rfl

theorem deleted_inner (a : AuthorResult) :
    quotePass (some true) false .deleted a = quotePass (some true) false .missingPost a ∧
    quotePass (some true) false .failed a = .innerUnresolved := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

/-- Three sources of a client visibility reason, after projecting away copy and links. -/
inductive Reason where
  | safety (action : Action)
  | legacy | unspecified
  deriving DecidableEq

def toReason (a : Action) (r : Option Reason) : Option Reason :=
  match r, a with
  | some (.safety x), _ => some (.safety x)
  | _, .allow => none
  | _, .interstitial => some (.safety .interstitial)
  | _, _ => some (r.getD .unspecified)

theorem safety_reason_priority (a b : Action) :
    toReason a (some (.safety b)) = some (.safety b) ∧
    toReason .allow (some .legacy) = none := by
      refine ⟨?_, ?_⟩
      · rfl
      · rfl

theorem client_fallback :
    toReason .notEvaluated none = some .unspecified ∧
    toReason .downrank none = some .unspecified ∧
    toReason .avoid none = some .unspecified ∧
    toReason .interstitial none = some (.safety .interstitial) := by
      refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_⟩
          · rfl
          · rfl

end XAlgoAudit.Visibility
