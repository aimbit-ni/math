-- SPDX-License-Identifier: MIT
-- Formal audit of `codex-rs/network-proxy` (`domain_matcher.rs`, `policy.rs`).
-- Pure Lean 4, zero imports.

namespace CodexAudit.Network

structure IPv4 where
  a : UInt8
  b : UInt8
  c : UInt8
  d : UInt8
  deriving DecidableEq, Repr

inductive IpAddr where
  | v4 (ip : IPv4)
  | v4Mapped (ip : IPv4)
  | nat64 (ip : IPv4)
  | otherV6 (id : Nat)
  deriving DecidableEq, Repr

/-- Mirrors `canonical_ip_for_restrictions` (`network-proxy/src/policy.rs:81-90`):
    maps both `::ffff:a.b.c.d` and RFC 6052 `64:ff9b::a.b.c.d` to IPv4 `a.b.c.d`. -/
def canonicalIpForRestrictions : IpAddr → IpAddr
  | .v4 ip => .v4 ip
  | .v4Mapped ip => .v4 ip
  | .nat64 ip => .v4 ip
  | .otherV6 n => .otherV6 n

/-- Mirrors Rust `IpAddr::to_canonical()`: maps `::ffff:a.b.c.d` to IPv4 but leaves
    NAT64 `64:ff9b::a.b.c.d` as IPv6. -/
def toCanonical : IpAddr → IpAddr
  | .v4 ip => .v4 ip
  | .v4Mapped ip => .v4 ip
  | .nat64 ip => .nat64 ip
  | .otherV6 n => .otherV6 n

inductive Rule where
  | exactV4 (ip : IPv4)
  | prefix16V4 (a b : UInt8)
  | prefix24V4 (a b c : UInt8)
  | mappedPrefix16V4 (a b : UInt8)
  | nat64All
  deriving DecidableEq, Repr

def ruleInLiterals : Rule → Option IpAddr
  | .exactV4 ip => some (.v4 ip)
  | _ => none

def ruleMatchesAddr (r : Rule) (addr : IpAddr) : Bool :=
  match r, addr with
  | .exactV4 p, .v4 ip => p == ip
  | .prefix16V4 a b, .v4 ip => a == ip.a && b == ip.b
  | .prefix24V4 a b c, .v4 ip => a == ip.a && b == ip.b && c == ip.c
  | .mappedPrefix16V4 a b, .v4Mapped ip => a == ip.a && b == ip.b
  | .nat64All, .nat64 _ => true
  | _, _ => false

def matchesAddrWithMapped (r : Rule) (addr : IpAddr) : Bool :=
  match addr with
  | .v4 ip => ruleMatchesAddr r (.v4 ip) || ruleMatchesAddr r (.v4Mapped ip)
  | other => ruleMatchesAddr r other

/-- Upstream `DomainPatternSet::restricts_ip` (`domain_matcher.rs:79-94`): checks exact
    literals on `destination` but matches wildcards only against `ip.to_canonical()`. -/
def restrictsIpUpstream (r : Rule) (ip : IpAddr) : Bool :=
  let destination := canonicalIpForRestrictions ip
  if ruleInLiterals r == some destination then
    true
  else
    matchesAddrWithMapped r (toCanonical ip)

/-- Repaired `restrictsIp`: checks wildcards against `destination` and, when distinct,
    against `ip.to_canonical()` so both IPv4 restrictions and `64:ff9b::*` route rules hold. -/
def restrictsIpFixed (r : Rule) (ip : IpAddr) : Bool :=
  let destination := canonicalIpForRestrictions ip
  if ruleInLiterals r == some destination then
    true
  else
    matchesAddrWithMapped r destination ||
      (toCanonical ip != destination && matchesAddrWithMapped r (toCanonical ip))

/-- Upstream counterexample: `169.254.*` blocks IPv4 and `::ffff:169.254.169.254`
    but allows RFC 6052 NAT64 `64:ff9b::169.254.169.254`. -/
theorem upstream_nat64_wildcard_bypass_witness :
    let r := Rule.prefix16V4 169 254
    let v4 : IPv4 := ⟨169, 254, 169, 254⟩
    restrictsIpUpstream r (.v4 v4) = true ∧
    restrictsIpUpstream r (.v4Mapped v4) = true ∧
    restrictsIpUpstream r (.nat64 v4) = false := by
  refine ⟨?_, ?_⟩
  · rfl
  · refine ⟨?_, ?_⟩
    · rfl
    · rfl

/-- Upstream counterexample: `8.8.8.*` blocks `8.8.8.8` but allows `64:ff9b::8.8.8.8`. -/
theorem upstream_nat64_prefix24_bypass_witness :
    let r := Rule.prefix24V4 8 8 8
    let v4 : IPv4 := ⟨8, 8, 8, 8⟩
    restrictsIpUpstream r (.v4 v4) = true ∧
    restrictsIpUpstream r (.nat64 v4) = false := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

/-- Repaired `restrictsIpFixed` preserves every IPv4 restriction on its NAT64 embedding. -/
theorem fixed_restricts_nat64_like_v4 (r : Rule) (v4 : IPv4) :
    restrictsIpFixed r (.v4 v4) = true → restrictsIpFixed r (.nat64 v4) = true := by
  cases v4
  simp only [restrictsIpFixed, canonicalIpForRestrictions, ruleInLiterals, matchesAddrWithMapped, toCanonical, ruleMatchesAddr] at *
  first | rfl | grind | omega | (constructor <;> first | omega | grind) | (simp_all; done)

/-- Repaired `restrictsIpFixed` gives identical decisions for IPv4 and `::ffff:0:0/96` IPv4-mapped addresses. -/
theorem fixed_restricts_mapped_iff_v4 (r : Rule) (v4 : IPv4) :
    restrictsIpFixed r (.v4Mapped v4) = restrictsIpFixed r (.v4 v4) := by
  rfl

/-- For any IPv4-targeting rule (excluding `nat64All`), `restrictsIpFixed` agrees across
    IPv4, IPv4-mapped IPv6, and NAT64 embeddings. -/
theorem fixed_nat64_equiv_v4_on_non_route_rule (r : Rule) (v4 : IPv4) (h : r ≠ .nat64All) :
    restrictsIpFixed r (.nat64 v4) = restrictsIpFixed r (.v4 v4) := by
  cases v4
  simp only [CodexAudit.Network.restrictsIpFixed, CodexAudit.Network.canonicalIpForRestrictions, CodexAudit.Network.ruleInLiterals, CodexAudit.Network.matchesAddrWithMapped, CodexAudit.Network.toCanonical, CodexAudit.Network.ruleMatchesAddr] at *
  first | rfl | grind | omega | (constructor <;> first | omega | grind) | (simp_all; done)

/-- Route wildcard `64:ff9b::*` still restricts `64:ff9b::v4` without restricting plain IPv4. -/
theorem fixed_nat64_route_wildcard_preserved (v4 : IPv4) :
    restrictsIpFixed .nat64All (.nat64 v4) = true ∧
    restrictsIpFixed .nat64All (.v4 v4) = false := by
  refine ⟨?_, ?_⟩
  · rfl
  · (cases v4; simp only [restrictsIpFixed, canonicalIpForRestrictions, ruleInLiterals, matchesAddrWithMapped, toCanonical, ruleMatchesAddr] at *; first | rfl | grind | omega | (constructor <;> first | omega | grind) | (simp_all; done))

inductive PatChar where
  | star
  | qmark
  | lit (c : Char)
  deriving DecidableEq, Repr

/-- Glob matcher modeling `domain_matcher.rs:283-307`. -/
def globMatch : List PatChar → List Char → Bool
  | [], [] => true
  | [], _ :: _ => false
  | .star :: ps, [] => globMatch ps []
  | .star :: ps, h :: hs => globMatch ps (h :: hs) || globMatch (.star :: ps) hs
  | .qmark :: _, [] => false
  | .qmark :: ps, _ :: hs => globMatch ps hs
  | .lit _ :: _, [] => false
  | .lit c :: ps, h :: hs => (c == h) && globMatch ps hs

def isAllWildcards (p : List PatChar) : Bool :=
  p.all (fun ch => ch == .star || ch == .qmark)

def hasStar (p : List PatChar) : Bool :=
  p.any (fun ch => ch == .star)

def countQmark : List PatChar → Nat
  | [] => 0
  | .qmark :: rest => 1 + countQmark rest
  | _ :: rest => countQmark rest

/-- Upstream `is_global_wildcard_domain_pattern` (`domain_matcher.rs:255-260`): only rejects `"*"`. -/
def isGlobalWildcardUpstream (p : List PatChar) : Bool :=
  p == [.star]

/-- Repaired check: rejects any wildcard-only pattern with at least one `*` and at most one `?`. -/
def isGlobalWildcardFixed (p : List PatChar) : Bool :=
  isAllWildcards p && hasStar p && countQmark p <= 1

/-- Upstream counterexample: `?*` and `*?` bypass the global wildcard guard. -/
theorem upstream_accepts_qmark_star_and_star_qmark :
    isGlobalWildcardUpstream [.qmark, .star] = false ∧
    isGlobalWildcardUpstream [.star, .qmark] = false := by
  simp [isGlobalWildcardUpstream]

/-- Upstream counterexample: `*?*` also bypasses `isGlobalWildcardUpstream`. -/
theorem upstream_accepts_star_qmark_star :
    isGlobalWildcardUpstream [.star, .qmark, .star] = false := by
  exact upstream_accepts_qmark_star_and_star_qmark.1

/-- The single-star pattern matches every host string. -/
theorem star_matches_all (h : List Char) :
    globMatch [.star] h = true := by
  induction h <;> try grind [globMatch]

/-- `?*` matches every non-empty host string. -/
theorem qmark_star_matches_all_nonempty (h : List Char) :
    h ≠ [] → globMatch [.qmark, .star] h = true := by
  intro _h1
  have := @star_matches_all
  induction h <;> try grind [globMatch]

theorem star_qmark_matches_singleton (c : Char) :
    globMatch [.star, .qmark] [c] = true := by
  simp [globMatch]

theorem star_qmark_matches_cons (hs : List Char) (c : Char) :
    globMatch [.star, .qmark] (c :: hs) = true := by
  induction hs <;> try grind [globMatch]

/-- `*?` matches every non-empty host string. -/
theorem star_qmark_matches_all_nonempty (h : List Char) :
    h ≠ [] → globMatch [.star, .qmark] h = true := by
  have := @star_qmark_matches_cons
  induction h <;> simp_all

/-- `*?*` matches every non-empty host string. -/
theorem star_qmark_star_matches_all_nonempty (h : List Char) :
    h ≠ [] → globMatch [.star, .qmark, .star] h = true := by
  induction h <;> try grind [globMatch]

/-- Repaired global wildcard guard rejects `?*`, `*?`, and `*?*`. -/
theorem fixed_rejects_universal_nonempty_wildcards :
    isGlobalWildcardFixed [.qmark, .star] = true ∧
    isGlobalWildcardFixed [.star, .qmark] = true ∧
    isGlobalWildcardFixed [.star, .qmark, .star] = true := by
  refine ⟨?_, ?_⟩
  · rfl
  · refine ⟨?_, ?_⟩
    · rfl
    · rfl

/-- Repaired guard still permits scoped wildcards (`*.a`) and two-character minimum wildcards (`??*`). -/
theorem fixed_allows_scoped_wildcard_and_exact :
    isGlobalWildcardFixed [.star, .lit '.', .lit 'a'] = false ∧
    isGlobalWildcardFixed [.qmark, .qmark, .star] = false := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

end CodexAudit.Network
