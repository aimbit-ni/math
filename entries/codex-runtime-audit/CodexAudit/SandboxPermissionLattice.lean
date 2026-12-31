-- SPDX-License-Identifier: MIT
-- Formal audit of `codex-rs/sandboxing/src/policy_transforms.rs`
-- (`glob_static_prefix_path`, `retain_constraining_deny_entries`, `merge_permission_profiles`).
-- Pure Lean 4, zero imports.

namespace CodexAudit.Sandbox

abbrev Path := List String

def isPrefix (p q : Path) : Bool :=
  q.take p.length == p

def pathsOverlap (a b : Path) : Bool :=
  isPrefix a b || isPrefix b a

inductive DenyGlob where
  | brace (base : Path) (alt1 alt2 : String) (leaf : String)
  | escapedLit (base : Path) (escapedSeg : String) (unescapedSeg : String) (leaf : String)
  | starSub (base : Path) (leaf : String)
  deriving DecidableEq, Repr

def globMatchesPath (g : DenyGlob) (p : Path) : Bool :=
  match g with
  | .brace base a1 a2 leaf =>
      p == base ++ [a1, leaf] || p == base ++ [a2, leaf]
  | .escapedLit base _ unescaped leaf =>
      p == base ++ [unescaped, leaf]
  | .starSub base leaf =>
      isPrefix base p && (match p.drop base.length with
        | [_, l] => l == leaf
        | _ => false)

/-- Upstream `glob_static_prefix_path` (`policy_transforms.rs:360-378`): scans only
    `['*', '?', '[', ']']` and treats `{a,b}` and POSIX `\` escapes as literal segments. -/
def globStaticPrefixUpstream : DenyGlob → Path
  | .brace base a1 a2 leaf => base ++ ["{" ++ a1 ++ "," ++ a2 ++ "}", leaf]
  | .escapedLit base escaped _ leaf => base ++ [escaped, leaf]
  | .starSub base _ => base

/-- Repaired prefix extraction: stops at brace alternation `{` and POSIX escape `\`. -/
def globStaticPrefixFixed : DenyGlob → Path
  | .brace base _ _ _ => base
  | .escapedLit base _ _ _ => base
  | .starSub base _ => base

def retainDeny (prefixFn : DenyGlob → Path) (g : DenyGlob) (grantPath : Path) : Bool :=
  pathsOverlap (prefixFn g) grantPath

/-- Upstream counterexample: `{secrets,keys}` brace deny rule is dropped during intersection
    even though it matches `/workspace/secrets/.env` inside grant `/workspace/secrets`. -/
theorem upstream_drops_brace_deny_witness :
    let g := DenyGlob.brace ["workspace"] "secrets" "keys" ".env"
    let grantPath := ["workspace", "secrets"]
    let target := ["workspace", "secrets", ".env"]
    isPrefix grantPath target = true ∧
    globMatchesPath g target = true ∧
    retainDeny globStaticPrefixUpstream g grantPath = false := by
  intro g
  intro grantPath
  intro target
  refine ⟨?_, ?_⟩
  · first | assumption | rfl | contradiction
  · refine ⟨?_, ?_⟩
    · first | assumption | rfl | contradiction
    · first | assumption | rfl | contradiction

/-- Upstream counterexample: POSIX backslash-escaped deny rule `sec\rets` is dropped
    during intersection even though it matches `/workspace/secrets/.env`. -/
theorem upstream_drops_escape_deny_witness :
    let g := DenyGlob.escapedLit ["workspace"] "sec\\rets" "secrets" ".env"
    let grantPath := ["workspace", "secrets"]
    let target := ["workspace", "secrets", ".env"]
    isPrefix grantPath target = true ∧
    globMatchesPath g target = true ∧
    retainDeny globStaticPrefixUpstream g grantPath = false := by
  intro g
  intro grantPath
  intro target
  refine ⟨?_, ?_⟩
  · first | assumption | rfl | contradiction
  · refine ⟨?_, ?_⟩
    · first | assumption | rfl | contradiction
    · first | assumption | rfl | contradiction

/-- Any two lexical prefixes of a common path overlap. -/
theorem isPrefix_overlap_of_common_ext (a b p : Path) :
    isPrefix a p = true → isPrefix b p = true → pathsOverlap a b = true := by
  grind [pathsOverlap, isPrefix]

/-- Repaired retention is sound for brace-alternation deny globs. -/
theorem fixed_retain_brace_sound (base grantPath p : Path) (a1 a2 leaf : String) :
    isPrefix grantPath p = true →
    globMatchesPath (.brace base a1 a2 leaf) p = true →
    retainDeny globStaticPrefixFixed (.brace base a1 a2 leaf) grantPath = true := by
  grind [retainDeny, globStaticPrefixFixed, isPrefix, globMatchesPath, pathsOverlap]

/-- Repaired retention is sound for POSIX backslash-escaped deny globs. -/
theorem fixed_retain_escaped_sound (base grantPath p : Path) (esc unesc leaf : String) :
    isPrefix grantPath p = true →
    globMatchesPath (.escapedLit base esc unesc leaf) p = true →
    retainDeny globStaticPrefixFixed (.escapedLit base esc unesc leaf) grantPath = true := by
  grind [retainDeny, globStaticPrefixFixed, isPrefix, globMatchesPath, pathsOverlap]

/-- Repaired retention is sound for wildcard-segment deny globs. -/
theorem fixed_retain_star_sound (base grantPath p : Path) (leaf : String) :
    isPrefix grantPath p = true →
    globMatchesPath (.starSub base leaf) p = true →
    retainDeny globStaticPrefixFixed (.starSub base leaf) grantPath = true := by
  grind [retainDeny, globStaticPrefixFixed, isPrefix, globMatchesPath, pathsOverlap]

inductive NetState where
  | absent
  | disabled
  | enabled
  deriving DecidableEq, Repr

structure Profile where
  network : NetState
  hasFs : Bool
  deriving DecidableEq, Repr

def Profile.isEmpty (p : Profile) : Bool :=
  p.network == .absent && !p.hasFs

def Profile.empty : Profile := { network := .absent, hasFs := false }

/-- Upstream `merge_permission_profiles` network branch (`policy_transforms.rs:103-119`):
    collapses `Some(false)` to `None` (`absent`). -/
def mergeNetworkUpstream (a b : NetState) : NetState :=
  match a, b with
  | .enabled, _ => .enabled
  | _, .enabled => .enabled
  | _, _ => .absent

/-- Repaired join on `absent < disabled < enabled`. -/
def mergeNetworkFixed (a b : NetState) : NetState :=
  match a, b with
  | .enabled, _ => .enabled
  | _, .enabled => .enabled
  | .disabled, _ => .disabled
  | _, .disabled => .disabled
  | .absent, .absent => .absent

def mergeProfileWith (mergeNet : NetState → NetState → NetState)
    (base perms : Option Profile) : Option Profile :=
  match perms with
  | none => base
  | some p =>
      match base with
      | some b =>
          let merged : Profile := { network := mergeNet b.network p.network, hasFs := b.hasFs || p.hasFs }
          if merged.isEmpty then none else some merged
      | none =>
          if p.isEmpty then none else some p

def mergeProfileUpstream := mergeProfileWith mergeNetworkUpstream
def mergeProfileFixed := mergeProfileWith mergeNetworkFixed

/-- Upstream counterexample: explicit `network.enabled = some false` is erased when merged
    with itself, with an empty profile, or with an FS-only profile. -/
theorem upstream_erases_explicit_false_witness :
    let netFalse : Profile := { network := .disabled, hasFs := false }
    let fsOnly : Profile := { network := .absent, hasFs := true }
    netFalse.isEmpty = false ∧
    mergeProfileUpstream (some netFalse) (some netFalse) = none ∧
    mergeProfileUpstream (some netFalse) (some Profile.empty) = none ∧
    mergeProfileUpstream (some netFalse) none = some netFalse ∧
    mergeProfileUpstream (some netFalse) (some fsOnly) = some fsOnly := by
  refine ⟨?_, ?_⟩
  · rfl
  · refine ⟨?_, ?_⟩
    · rfl
    · refine ⟨?_, ?_⟩
      · rfl
      · refine ⟨?_, ?_⟩
        · rfl
        · rfl

/-- Repaired `mergeProfileFixed` is idempotent on non-empty profiles. -/
theorem fixed_merge_idempotent (p : Profile) :
    p.isEmpty = false → mergeProfileFixed (some p) (some p) = some p := by
  cases p
  simp only [mergeProfileFixed, Profile.isEmpty, mergeProfileWith, mergeNetworkFixed] at *
  first | rfl | grind | omega | (constructor <;> first | omega | grind) | (simp_all; done)

/-- Merging a non-empty profile with `Profile.empty` equals merging with `none`. -/
theorem fixed_merge_empty_right_equiv_none (p : Profile) :
    p.isEmpty = false →
    mergeProfileFixed (some p) (some Profile.empty) = mergeProfileFixed (some p) none := by
  intro h
  cases p
  simp_all [mergeProfileFixed, Profile.empty, Profile.isEmpty, mergeProfileWith, mergeNetworkFixed]
  grind

/-- Repaired `mergeProfileFixed` is commutative on normalized optional profiles. -/
theorem fixed_merge_commutative (a b : Option Profile) :
    (∀ p, a = some p → p.isEmpty = false) →
    (∀ p, b = some p → p.isEmpty = false) →
    mergeProfileFixed a b = mergeProfileFixed b a := by
  intro h h1
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some q =>
      have hq := h1 q rfl
      simp [mergeProfileFixed, mergeProfileWith, hq]
  | some p =>
    cases b with
    | none =>
      have hp := h p rfl
      simp [mergeProfileFixed, mergeProfileWith, hp]
    | some q =>
      cases p with | mk pn pf =>
      cases q with | mk qn qf =>
      cases pn <;> cases qn <;> cases pf <;> cases qf <;> rfl

/-- Repaired `mergeProfileFixed` preserves explicit `disabled` state. -/
theorem fixed_merge_preserves_explicit_false (a : Profile) :
    a.network = .disabled →
    mergeProfileFixed (some a) (some Profile.empty) = some a := by
  cases a
  simp only [mergeProfileFixed, Profile.empty, mergeProfileWith, mergeNetworkFixed, Profile.isEmpty] at *
  first | rfl | grind | omega | (constructor <;> first | omega | grind) | (simp_all; done)

/-- `mergeNetworkFixed` is associative. -/
theorem fixed_merge_network_associative (a b c : NetState) :
    mergeNetworkFixed (mergeNetworkFixed a b) c =
      mergeNetworkFixed a (mergeNetworkFixed b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `mergeNetworkFixed` has `enabled` as an absorbing top element. -/
theorem fixed_merge_network_enabled_absorbs (a : NetState) :
    mergeNetworkFixed .enabled a = .enabled ∧
    mergeNetworkFixed a .enabled = .enabled := by
  refine ⟨?_, ?_⟩
  · rfl
  · cases a <;> rfl

/-- `none` is a two-sided identity for `mergeProfileFixed` on normalized profiles. -/
theorem fixed_merge_none_identity (a : Option Profile)
    (ha : ∀ p, a = some p → p.isEmpty = false) :
    mergeProfileFixed none a = a ∧ mergeProfileFixed a none = a := by
  refine ⟨?_, ?_⟩
  · apply fixed_merge_commutative <;> try assumption
    intro p
    intro h
    contradiction
  · rfl

end CodexAudit.Sandbox
