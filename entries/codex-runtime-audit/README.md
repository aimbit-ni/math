# Splicing, Sandbox Boundaries and Policy Preservation in the OpenAI Codex Runtime (`CodexAudit`)

A formal specification audit of **[openai/codex](https://github.com/openai/codex/tree/cfbdbdcc4a6308425c91e70d30fca332f1bdd530)** at commit `cfbdbdcc4a6308425c91e70d30fca332f1bdd530` (2026-12-28). The library contains **105 verified proofs** in pure Lean 4 `v4.33.1` with zero external library imports per leaf module. All proofs use only standard Lean axioms, with no `sorry`, `admit`, `native_decide` or `bv_decide`.

Each module models an upstream security, policy or state-machine boundary alongside a repaired specification. The proofs separate concrete counterexamples against the modeled upstream logic from invariance and conservation properties that hold after the repair. The [witness report](FINDINGS_AND_WITNESSES.md) maps every finding to pinned upstream lines and states the scope of each model.

The [upstream repository](https://github.com/openai/codex/blob/cfbdbdcc4a6308425c91e70d30fca332f1bdd530/LICENSE) is licensed under Apache-2.0. All Lean specifications, proofs, documentation and [cleanroom C++17 tests](verify/) in this entry are original work released under the [MIT License](LICENSE).

## Module Overview

| Module | Proofs | Scope |
|---|---:|---|
| [`CodexAudit/ApplyPatchAndSplicing.lean`](CodexAudit/ApplyPatchAndSplicing.lean) | **22** | Context-anchored additions, trailing blank-line stripping, slice replacement safety and streaming patch termination |
| [`CodexAudit/NetworkDomainAndNat64.lean`](CodexAudit/NetworkDomainAndNat64.lean) | **16** | RFC 6052 NAT64 and IPv4-mapped wildcard matching, route preservation and universal non-empty wildcards |
| [`CodexAudit/SandboxPermissionLattice.lean`](CodexAudit/SandboxPermissionLattice.lean) | **14** | Glob static-prefix retention for brace alternation and escapes, and permission merge semilattice laws |
| [`CodexAudit/ExecPolicyAndApprovalCache.lean`](CodexAudit/ExecPolicyAndApprovalCache.lean) | **16** | Policy fingerprint collisions, per-protocol network preservation, Windows executable suffixes and host normalization |
| [`CodexAudit/ShellSafetyAndCommandSummary.lean`](CodexAudit/ShellSafetyAndCommandSummary.lean) | **18** | Dangerous-command wrapper unwrapping, `sed -n` side effects, formatting helpers and `xargs -d` parsing |
| [`CodexAudit/StreamParserAndTruncation.lean`](CodexAudit/StreamParserAndTruncation.lean) | **19** | Hidden-tag chunk-split invariance, truncation offset monotonicity, budget accounting and head-tail buffers |
| **Total** | **105** | **105 public source proofs and 0 private helpers** |

[`Axioms.lean`](Axioms.lean) contains exactly one `#print axioms` check for each of the 105 exported theorems.

## Key Mathematical & Systems Findings

### Patch anchoring and streaming termination bypasses

In [`codex-rs/apply-patch/src/file_update.rs:60-124`](https://github.com/openai/codex/blob/cfbdbdcc4a6308425c91e70d30fca332f1bdd530/codex-rs/apply-patch/src/file_update.rs#L60-L124), a pure addition chunk with `change_context` discards the computed `line_index` and appends at `original_lines.len()` (`ApplyPatch.upstream_ctx_pure_addition_wrong_index`). Separately, trailing empty-line sentinel stripping reduces `[""]` to `[]`; paired with [`seek_sequence.rs:18-20`](https://github.com/openai/codex/blob/cfbdbdcc4a6308425c91e70d30fca332f1bdd530/codex-rs/apply-patch/src/seek_sequence.rs#L18-L20), a single blank-line match with `eof = true` inserts at line 0 (`ApplyPatch.upstream_single_blank_eof_prepends_line_zero`), and a two-line match `[a, ""]` with `eof = false` strips the blank line and matches mid-file (`ApplyPatch.upstream_trailing_blank_retry_matches_middle`). In [`streaming_parser.rs:154-173`](https://github.com/openai/codex/blob/cfbdbdcc4a6308425c91e70d30fca332f1bdd530/codex-rs/apply-patch/src/streaming_parser.rs#L154-L173), `finish()` sets `EndedPatch` directly on `*** End Patch`, accepting both a lone end marker and a duplicate end marker (`ApplyPatch.upstream_accepts_lone_end_patch`, `ApplyPatch.upstream_accepts_duplicate_end_patch`).

### NAT64 and universal wildcard bypasses in network restrictions

In [`codex-rs/network-proxy/src/domain_matcher.rs:79-94`](https://github.com/openai/codex/blob/cfbdbdcc4a6308425c91e70d30fca332f1bdd530/codex-rs/network-proxy/src/domain_matcher.rs#L79-L94), `restricts_ip` compares exact literals against `canonical_ip_for_restrictions(ip)` from [`policy.rs:81-90`](https://github.com/openai/codex/blob/cfbdbdcc4a6308425c91e70d30fca332f1bdd530/codex-rs/network-proxy/src/policy.rs#L81-L90), but matches wildcards against `ip.to_canonical()`. RFC 6052 NAT64 addresses such as `64:ff9b::169.254.169.254` and `64:ff9b::8.8.8.8` therefore bypass IPv4 wildcard denylists (`Network.upstream_nat64_wildcard_bypass_witness`, `Network.upstream_nat64_prefix24_bypass_witness`). The repaired matcher checks wildcards against both canonical forms while keeping `64:ff9b::*` route rules scoped to NAT64 (`Network.fixed_nat64_equiv_v4_on_non_route_rule`, `Network.fixed_nat64_route_wildcard_preserved`). At lines 255-260, `is_global_wildcard_domain_pattern` rejects only `"*"`, leaving `"?*"`, `"*?"` and `"*?*"` unblocked even though each matches every non-empty host (`Network.qmark_star_matches_all_nonempty`, `Network.star_qmark_matches_all_nonempty`, `Network.star_qmark_star_matches_all_nonempty`).

### Dropped deny globs and lost denials in sandbox transforms

In [`codex-rs/sandboxing/src/policy_transforms.rs:360-378`](https://github.com/openai/codex/blob/cfbdbdcc4a6308425c91e70d30fca332f1bdd530/codex-rs/sandboxing/src/policy_transforms.rs#L360-L378), `glob_static_prefix_path` scans only `['*', '?', '[', ']']`. Brace alternations `{secrets,keys}` and POSIX backslash escapes `sec\rets` are treated as literal segments and dropped during intersection (`Sandbox.upstream_drops_brace_deny_witness`, `Sandbox.upstream_drops_escape_deny_witness`). At lines 93-145, `merge_permission_profiles` collapses explicit `enabled: Some(false)` to `None`, breaking idempotence and empty-right identity (`Sandbox.upstream_erases_explicit_false_witness`). The repaired merge restores idempotence, commutativity, network associativity, `none` identity and `enabled` absorption.

### Policy fingerprints, wrapper flags and streaming splits

`RequirementsExecPolicy::fingerprint` in [`codex-rs/execpolicy-rules/src/policy.rs:48-66`](https://github.com/openai/codex/blob/cfbdbdcc4a6308425c91e70d30fca332f1bdd530/codex-rs/execpolicy-rules/src/policy.rs#L48-L66) omits `network_rules` and `host_executables_by_name`, causing approval cache key collisions at [`core/src/tools/approvals.rs:889-897`](https://github.com/openai/codex/blob/cfbdbdcc4a6308425c91e70d30fca332f1bdd530/codex-rs/core/src/tools/approvals.rs#L889-L897) (`ExecPolicy.refutes_upstream_fingerprint_network`, `ExecPolicy.refutes_upstream_fingerprint_host_eval`). In [`is_dangerous_command.rs:132-184`](https://github.com/openai/codex/blob/cfbdbdcc4a6308425c91e70d30fca332f1bdd530/codex-rs/shell-command/src/command_safety/is_dangerous_command.rs#L132-L184), `sudo -u`, `sudo --`, `env -u`, `env -S`, `command` and `exec` all bypass the `ForcedRm` check feeding [`core/src/exec_policy.rs:897`](https://github.com/openai/codex/blob/cfbdbdcc4a6308425c91e70d30fca332f1bdd530/codex-rs/core/src/exec_policy.rs#L897). In [`inline_hidden_tag.rs:111-165`](https://github.com/openai/codex/blob/cfbdbdcc4a6308425c91e70d30fca332f1bdd530/codex-rs/utils/stream-parser/src/inline_hidden_tag.rs#L111-L165), overlapping multi-spec openers violate chunk-split invariance (`Streaming.bug1_same_offset_refuted`, `Streaming.bug2_earlier_offset_refuted`).

The [complete findings](FINDINGS_AND_WITNESSES.md) also cover Windows `.exe`/`.cmd` suffix lookup, `normalize_network_rule_host` port and `@`-userinfo handling, `sed -n` and `xargs -d` classification, truncation offset monotonicity and `HeadTailBuffer` invariants. The audit models selected pure functions at the pinned revision and makes no estimate of production frequency or end-to-end runtime equivalence.

## Verification

Run from the collection root with the pinned Lean toolchain, Python 3.11 or later, Make and a C++17 compiler.

```bash
lake build CodexAudit
bash scripts/verify_all.sh entries/codex-runtime-audit
make -C entries/codex-runtime-audit/verify test
make -C entries/codex-runtime-audit/verify clean
```

The [test guide](verify/README.md) documents all six standalone companion groups. The host tests require no upstream checkout, network access or running services.

## Open Directions

- Prove general universally quantified bounds and EOF-anchoring lemmas for `findExact`, `seekSequenceFixed` and `computeReplacementsFixed`, extending the concrete witnesses in `ApplyPatchAndSplicing.lean`.
- Prove full general associativity of `mergeProfileFixed` on `Option Profile` and uniform constructor-independent soundness across `DenyGlob` in `SandboxPermissionLattice.lean`.
- Prove `HeadTailBuffer::push_buffer` monoid homomorphism for arbitrary `MAX_BYTES` and arbitrary byte lists, generalizing the zero- and four-byte witnesses and C++17 exhaustive sweep over `MAX_BYTES = 0..6`.
- Extend the `ShellSafety` wrapper model with arbitrary wrapper-depth bounds matching `MAX_DANGEROUS_COMMAND_WRAPPER_DEPTH` and prove general wrapper preservation for `dangerousMatchFixedGo`.

## Citation

```bibtex
@misc{ioannidis2026codexaudit,
  author       = {Ioannidis, Nikolaos},
  title        = {Splicing, Sandbox Boundaries and Policy Preservation in the {OpenAI} {Codex} Runtime},
  year         = {2026},
  howpublished = {\url{https://github.com/aimbit-ni/math/tree/main/entries/codex-runtime-audit}}
}
```
