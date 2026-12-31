-- SPDX-License-Identifier: MIT
-- Formal audit of `codex-rs/execpolicy-rules/src/{policy,rule}.rs` and
-- `codex-rs/core/src/tools/approvals.rs`. Pure Lean 4, zero imports.

namespace CodexAudit.ExecPolicy

inductive Decision where
  | allow
  | prompt
  | promptUser
  | forbidden
  deriving DecidableEq, Repr

def Decision.rank : Decision → Nat
  | .allow => 0
  | .prompt => 1
  | .promptUser => 2
  | .forbidden => 3

def Decision.ge (a b : Decision) : Bool :=
  a.rank ≥ b.rank

inductive Protocol where
  | http
  | https
  | socks5Tcp
  | socks5Udp
  deriving DecidableEq, Repr

structure PrefixRule where
  program : Nat
  decision : Decision
  deriving DecidableEq, Repr

structure NetworkRule where
  host : Nat
  protocol : Protocol
  decision : Decision
  deriving DecidableEq, Repr

structure HostExe where
  name : Nat
  paths : List Nat
  deriving DecidableEq, Repr

structure Policy where
  prefixRules : List PrefixRule
  networkRules : List NetworkRule
  hostExes : List HostExe
  deriving DecidableEq, Repr

/-- Upstream `RequirementsExecPolicy::fingerprint` (`policy.rs:48-57`): hashes only
    `rules_by_program`, omitting `network_rules` and `host_executables_by_name`. -/
def fingerprintUpstream (p : Policy) : List PrefixRule :=
  p.prefixRules

def policyEqUpstream (p q : Policy) : Bool :=
  fingerprintUpstream p == fingerprintUpstream q

def effectiveNetDecisionOpt (rules : List NetworkRule) (host : Nat) (proto : Protocol) : Option Decision :=
  rules.foldl (fun acc r =>
    if r.host == host && r.protocol == proto then some r.decision else acc) none

def hasHostPath (exes : List HostExe) (name path : Nat) : Bool :=
  exes.any (fun e => e.name == name && e.paths.contains path)

def evalCmd (p : Policy) (basename path : Nat) : Option Decision :=
  if hasHostPath p.hostExes basename path then
    match p.prefixRules.find? (fun r => r.program == basename) with
    | some r => some r.decision
    | none => none
  else
    none

structure FixedFingerprint where
  prefixRules : List PrefixRule
  networkRules : List NetworkRule
  hostExes : List HostExe
  deriving DecidableEq, Repr

/-- Repaired fingerprint incorporating prefix rules, network rules, and host executables. -/
def fingerprintFixed (p : Policy) : FixedFingerprint :=
  { prefixRules := p.prefixRules
  , networkRules := p.networkRules
  , hostExes := p.hostExes }

/-- Upstream counterexample: adding a forbidden HTTPS rule leaves `policyEqUpstream` true
    while changing the effective network decision (stale cache hits in `approvals.rs:889-896`). -/
theorem refutes_upstream_fingerprint_network :
    let p : Policy := { prefixRules := [{ program := 0, decision := .prompt }], networkRules := [], hostExes := [] }
    let q : Policy := { prefixRules := [{ program := 0, decision := .prompt }], networkRules := [{ host := 0, protocol := .https, decision := .forbidden }], hostExes := [] }
    policyEqUpstream p q = true ∧
    effectiveNetDecisionOpt p.networkRules 0 .https ≠ effectiveNetDecisionOpt q.networkRules 0 .https := by
  refine ⟨?_, ?_⟩
  · rfl
  · intro h
    contradiction

/-- Upstream counterexample: adding a host executable binding leaves `policyEqUpstream` true
    while changing command evaluation. -/
theorem refutes_upstream_fingerprint_host_eval :
    let p : Policy := { prefixRules := [{ program := 0, decision := .prompt }], networkRules := [], hostExes := [] }
    let q : Policy := { prefixRules := [{ program := 0, decision := .prompt }], networkRules := [], hostExes := [{ name := 0, paths := [1] }] }
    policyEqUpstream p q = true ∧
    evalCmd p 0 1 ≠ evalCmd q 0 1 := by
  refine ⟨?_, ?_⟩
  · rfl
  · intro h
    contradiction

/-- Equal repaired fingerprints yield identical network decisions for every host and protocol. -/
theorem fixed_fingerprint_preserves_network_decision
    (p q : Policy) (h : Nat) (proto : Protocol)
    (heq : fingerprintFixed p = fingerprintFixed q) :
    effectiveNetDecisionOpt p.networkRules h proto = effectiveNetDecisionOpt q.networkRules h proto := by
  cases p
  cases q
  simp only [CodexAudit.ExecPolicy.effectiveNetDecisionOpt, CodexAudit.ExecPolicy.fingerprintFixed] at *
  grind

/-- Equal repaired fingerprints yield identical host-executable command evaluations. -/
theorem fixed_fingerprint_preserves_host_eval
    (p q : Policy) (basename path : Nat)
    (heq : fingerprintFixed p = fingerprintFixed q) :
    evalCmd p basename path = evalCmd q basename path := by
  cases p
  cases q
  simp only [CodexAudit.ExecPolicy.evalCmd, CodexAudit.ExecPolicy.fingerprintFixed, CodexAudit.ExecPolicy.hasHostPath] at *
  first | rfl | grind | omega | (constructor <;> first | omega | grind) | (simp_all; done)

def compiledDeniedHosts (rules : List NetworkRule) : List Nat :=
  let step := fun (st : List Nat × List Nat) (r : NetworkRule) =>
    let (allowed, denied) := st
    match r.decision with
    | .allow =>
      (allowed.filter (· != r.host) ++ [r.host], denied.filter (· != r.host))
    | .forbidden =>
      (allowed.filter (· != r.host), denied.filter (· != r.host) ++ [r.host])
    | .prompt | .promptUser => st
  (rules.foldl step ([], [])).2

/-- Upstream `preserves_managed_requirements` network check (`policy.rs:252-256, 296-315`). -/
def preservesNetworkUpstream (snapshot managed : List NetworkRule) : Bool :=
  let reqDenied := compiledDeniedHosts managed
  let snapDenied := compiledDeniedHosts snapshot
  reqDenied.all (fun h => snapDenied.contains h)

def effectiveDecision (rules : List NetworkRule) (host : Nat) (proto : Protocol) : Decision :=
  rules.foldl (fun acc r =>
    if r.host == host && r.protocol == proto then r.decision else acc) .allow

/-- Repaired per-`(host, protocol)` check across all 4 `Decision` levels. -/
def preservesNetworkFixed (snapshot managed : List NetworkRule) : Bool :=
  managed.all (fun r =>
    Decision.ge (effectiveDecision snapshot r.host r.protocol) (effectiveDecision managed r.host r.protocol))

/-- Upstream counterexample 1: denying HTTP satisfies a managed HTTPS deny via protocol conflation. -/
theorem refutes_upstream_preserves_protocol_conflation :
    let managed : List NetworkRule := [{ host := 0, protocol := .https, decision := .forbidden }]
    let snapshot : List NetworkRule :=
      [{ host := 0, protocol := .https, decision := .allow },
       { host := 0, protocol := .http, decision := .forbidden }]
    preservesNetworkUpstream snapshot managed = true ∧
    effectiveDecision snapshot 0 .https = .allow := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

/-- Upstream counterexample 2: a later HTTP allow masks an earlier HTTPS deny in `managed`. -/
theorem refutes_upstream_preserves_masked_denial :
    ∃ snapshot : List NetworkRule,
      preservesNetworkUpstream snapshot
        [{ host := 0, protocol := .https, decision := .forbidden },
         { host := 0, protocol := .http, decision := .allow }] = true ∧
      effectiveDecision snapshot 0 .https = .allow := by
  refine ⟨[], ?_⟩
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

/-- Upstream counterexample 3: managed `Decision.prompt` rules are dropped completely. -/
theorem refutes_upstream_preserves_prompt_rule :
    ∃ snapshot : List NetworkRule,
      preservesNetworkUpstream snapshot
        [{ host := 0, protocol := .https, decision := .prompt }] = true ∧
      effectiveDecision snapshot 0 .https = .allow := by
  refine ⟨[], ?_⟩
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

/-- Repaired `preservesNetworkFixed` preserves the effective decision on every managed rule. -/
theorem fixed_preserves_sound_on_managed_rule
    (snapshot managed : List NetworkRule) (r : NetworkRule)
    (hmem : r ∈ managed)
    (hok : preservesNetworkFixed snapshot managed = true) :
    Decision.ge (effectiveDecision snapshot r.host r.protocol)
                (effectiveDecision managed r.host r.protocol) = true := by
  simp_all [Decision.ge, effectiveDecision, preservesNetworkFixed]

/-- `Decision.ge` is reflexive and transitive, forming a preorder over the 4 restriction levels. -/
theorem decision_ge_preorder :
    (∀ d : Decision, Decision.ge d d = true) ∧
    (∀ a b c : Decision, Decision.ge a b = true → Decision.ge b c = true → Decision.ge a c = true) := by
  refine ⟨?_, ?_⟩
  · intro d
    cases d <;> rfl
  · intro x b c h
    cases x <;> cases b <;> cases c <;> simp_all [Decision.ge, Decision.rank]

inductive WinProg where
  | git
  | gitExe
  | gitCmd
  deriving DecidableEq, Repr

def winLookupKey : WinProg → WinProg
  | .git => .git
  | .gitExe => .git
  | .gitCmd => .git

def winRuleMatchesUpstream (ruleFirst absBasename : WinProg) : Bool :=
  winLookupKey absBasename == ruleFirst

def winRuleMatchesFixed (ruleFirst absBasename : WinProg) : Bool :=
  winLookupKey absBasename == winLookupKey ruleFirst

/-- Upstream counterexample: Windows `.exe` host-executable rule misses bare lookup key. -/
theorem refutes_upstream_windows_host_exe_rule_matches :
    winLookupKey .gitExe = winLookupKey .git ∧
    winRuleMatchesUpstream .gitExe .git = false := by
  simp [winLookupKey, winRuleMatchesUpstream]

/-- Upstream counterexample: Windows `.cmd` host-executable rule misses bare lookup key. -/
theorem refutes_upstream_windows_host_cmd_rule_matches :
    winLookupKey .gitCmd = winLookupKey .git ∧
    winRuleMatchesUpstream .gitCmd .git = false := by
  exact ⟨refutes_upstream_windows_host_exe_rule_matches.1, refutes_upstream_windows_host_exe_rule_matches.2⟩

/-- Repaired Windows matcher agrees whenever `winLookupKey` agrees. -/
theorem fixed_windows_host_exe_rule_matches
    (ruleFirst absBasename : WinProg)
    (hsame : winLookupKey ruleFirst = winLookupKey absBasename) :
    winRuleMatchesFixed ruleFirst absBasename = true := by
  simp [winRuleMatchesFixed, hsame]

def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def stripPortOnce (chars : List Char) : List Char :=
  match chars.reverse.span (· != ':') with
  | (revPort, ':' :: revHost) =>
    if !revHost.isEmpty && !revPort.isEmpty && revPort.all isAsciiDigit && !revHost.contains ':' then
      revHost.reverse
    else
      chars
  | _ => chars

def stripTrailingDots (chars : List Char) : List Char :=
  (chars.reverse.dropWhile (· == '.')).reverse

/-- Upstream `normalize_network_rule_host` (`rule.rs:170-226`) modeled on trimmed character
    lists: strips port before trailing dots and does not reject `@`-userinfo. -/
def normalizeHostUpstream (s : List Char) : Option (List Char) :=
  if s.isEmpty then none
  else
    let noPort := stripPortOnce s
    let noDot := stripTrailingDots noPort
    if noDot.isEmpty then none else some noDot

/-- Repaired host normalizer on trimmed character lists: rejects `@`-userinfo, strips
    trailing dots before port removal, then trims trailing dots again. -/
def normalizeHostFixed (s : List Char) : Option (List Char) :=
  if s.isEmpty || s.contains '@' then none
  else
    let noDot1 := stripTrailingDots s
    let noPort := stripPortOnce noDot1
    let noDot2 := stripTrailingDots noPort
    if noDot2.isEmpty then none else some noDot2

/-- Upstream counterexample: `"api.example.com:443."` retains its `:443` suffix. -/
theorem upstream_normalize_keeps_port_before_trailing_dot :
    normalizeHostUpstream "api.example.com:443.".toList = some "api.example.com:443".toList := by
  first | assumption | rfl | contradiction

/-- Upstream counterexample: `"user@api.example.com"` is accepted despite `@`-userinfo. -/
theorem upstream_normalize_accepts_userinfo_at :
    normalizeHostUpstream "user@api.example.com".toList = some "user@api.example.com".toList := by
  first | assumption | rfl | contradiction

/-- Repaired normalizer strips both the trailing dot and the `:443` port. -/
theorem fixed_normalize_strips_trailing_dot_and_port :
    normalizeHostFixed "api.example.com:443.".toList = some "api.example.com".toList := by
  first | assumption | rfl | contradiction

/-- Repaired normalizer rejects `@`-userinfo hosts. -/
theorem fixed_normalize_rejects_userinfo_at (s : List Char)
    (h : s.contains '@' = true) :
    normalizeHostFixed s = none := by
  simp_all [normalizeHostFixed]

end CodexAudit.ExecPolicy
