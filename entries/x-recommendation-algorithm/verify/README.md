<!-- SPDX-License-Identifier: MIT -->
# Standalone witness tests

These original C++17 models exercise the examples in the [witness report](../FINDINGS_AND_WITNESSES.md). They use the standard library and require IEEE 754 binary32 and binary64 arithmetic with ordinary NaN and infinity behavior. Use the supplied optimization flags without fast-math. Run from this directory.

```bash
make clean
make test
make clean
```

The default target builds `audit`. The test target runs every group and exits unsuccessfully on the first failed check. The checks remain active when assertions are disabled. Override the compiler on the command line with `make CXX=clang++ test` after cleaning.

| Source | Coverage |
|---|---|
| [`audit.cpp`](audit.cpp) | 1,800 bitwise attention comparisons, all 511 nonempty directed graphs on three labeled vertices allowing loops, snapshot bounds, 11,664 sparse vector and cutoff combinations, calibration and aggregator reuse |
| [`ranking.cpp`](ranking.cpp) | Mixed and aligned history tiles, Gram determinant, rounded duplicate pivots, exponential overflow, a zero-weight NaN and finite batch centering |
| [`pipeline.cpp`](pipeline.cpp) | Reversed and truncated result batches, negative scores, two-ad spacing, conflicting payloads, stale scan keys and deletion queues |
| [`policy.cpp`](policy.cpp) | First-maximum ties, signed expiry via unsigned residues and the ledger budget transition |

Bitwise attention comparisons hold the order of the contributing keys fixed. The mixed-tile test uses equal logits, so it computes means directly. Other numerical checks use explicit predicates or an absolute tolerance of $2\times10^{-12}(1+|x|)$ for reference value $x$. The graph sweep uses three jump probabilities and five rounds per graph and probability. The sparse sweep uses all pairs of three-coordinate vectors over {0,1,2} and all pairs of support caps from 0 through 3.

The suite is independent of the upstream runtimes. It checks consequences of the modeled operations on a host CPU. It does not import the source, run a service, compile an accelerator kernel or measure deployed traffic.
