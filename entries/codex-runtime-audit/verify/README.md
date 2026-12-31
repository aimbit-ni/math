<!-- SPDX-License-Identifier: MIT -->
# Standalone witness tests

These original C++17 models exercise the counterexamples and repaired invariants in the [witness report](../FINDINGS_AND_WITNESSES.md). They use only the C++17 standard library and require no upstream checkout, network access, or running services. Run from this directory.

```bash
make clean
make test
make clean
```

The default target builds `audit`. The `test` target runs all six verification groups and exits non-zero on the first failed check. Checks remain active when `NDEBUG` is defined. Override the compiler with `make CXX=clang++ test` after cleaning.

| Group | Coverage |
|---|---|
| `apply_patch` | Context-scoped pure additions, trailing blank-line sentinel stripping, EOF anchoring, non-overlapping slice replacement, `StreamingPatchParser::finish()` mode checks, and exhaustive split checks for `\r\n` boundaries |
| `network` | IPv4, `::ffff:0:0/96` IPv4-mapped IPv6, and RFC 6052 `64:ff9b::/96` NAT64 wildcard matching; route wildcard preservation (`64:ff9b::*`); and exhaustive matching of `?*`, `*?`, and `*?*` over all strings up to length 4 on a 2-character alphabet |
| `sandbox` | Static glob-prefix retention for `{a,b}` brace alternations and POSIX backslash escapes, plus exhaustive verification of all 27 triples of network states and all 216 triples of normalized permission profiles for the repaired merge semilattice |
| `execpolicy` | Policy fingerprint collisions over network rules and host executables, all three `preserves_managed_requirements` network bypasses plus repaired 4-level preorder soundness, Windows `.exe`/`.cmd` suffix lookup normalization, and host normalization of ports, trailing dots, and `@`-userinfo |
| `shell_safety` | All six `ForcedRm` wrapper bypasses (`sudo -u`, `sudo --`, `env -u`, `env -S`, `command`, `exec`) and repaired wrapper invariance, `sed -n` with `-e w`, `-e e`, and `-f`, formatting helper side-effect checks (`tee`, `sort -o`, `xargs rm`), and `xargs -d` delimiter skipping |
| `streaming` | All binary and ternary chunk splits of overlapping `InlineHiddenTagParser` inputs, `rendered_offset` monotonicity and bounds sweeps, `split_budget` / token-rounding checks, and exhaustive `HeadTailBuffer::push_buffer` monoid homomorphism verification for `MAX_BYTES = 0..6` |

The suite checks consequences of the modeled operations on a host CPU. It does not import upstream Rust crates, spawn shell commands, or estimate production frequency.
