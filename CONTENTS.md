# Thematic Catalogue

Every development below compiles in stock **Lean 4 (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`)** with `0 sorry` (`-E hasSorry`), no `native_decide` / `bv_decide`, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), audited across all compiled `TheoremVal` and `DefinitionVal` constants (including `private` declarations) and verified for exact 1:1 exported-theorem manifest coverage by [`scripts/verify_all.sh`](scripts/verify_all.sh).

The eight entries contain **3,393 source proofs** across the domains below. Chronological additions (`[New]`) and subsequent expansions (`[Extended]`) are recorded in [`HISTORY.md`](HISTORY.md).

---

## Machine Learning & Representation Theory

### [Kernel Identifiability, Adapter Stitching, and Weight-Space Gauge Quotients for the Platonic Representation Hypothesis](entries/platonic-representations/)
- **Library:** `PlatonicRep` (**953 proofs**: `60` public + `893` private helpers)
- **Abstract:** Formalizes finite-dimensional linear algebra behind the Platonic Representation Hypothesis (Huh et al., `arXiv:2405.07987`) for representations on arbitrary input types. Equal inner-product kernels and $d$ spanning anchors determine a unique orthogonal map on every input. Two models that solve the same full-rank family of linear tasks are related by an invertible matrix, and exact whitening on a common sample makes it orthogonal. The binary NCE pair risk has the log-odds score as its unique minimizer, and a state with negative self-PMI rules out a pointwise optimal encoder without an additive offset. An adapter with anchor residual $\delta$ and alignment defect $\varepsilon$ has error at most $\varepsilon + (\delta + \varepsilon) \sum_i |c_i|$ on inputs with anchor coefficients $c_i$, while anchors that do not span allow an exact fit with error twice the feature norm. Further results cover orthogonal Procrustes, gauge symmetries and midpoint collapse in weight space, expert merging on one backbone, and point sets $\lbrace 0, 1, 3 \rbrace$ and $\lbrace 0, 1, 4 \rbrace$ that agree on every distance comparison but have linear CKA below $1$.

---

## Software Systems & Security Policy Verification

### [Splicing, Sandbox Boundaries and Policy Preservation in the OpenAI Codex Runtime](entries/codex-runtime-audit/)
- **Library:** `CodexAudit` (**105 public proofs**)
- **Abstract:** Audits `openai/codex` at `cfbdbdcc4a6308425c91e70d30fca332f1bdd530` across six pure Lean 4 modules with zero external imports per leaf module. Counterexamples cover context-anchored pure additions and trailing blank-line sentinel stripping in `apply-patch`, streaming patch termination without a begin marker or with duplicate end markers, RFC 6052 NAT64 (`64:ff9b::/96`) and universal non-empty wildcard (`?*`, `*?`, `*?*`) denylist bypasses in `network-proxy`, dropped brace-alternation and POSIX-escaped deny-read globs under sandbox permission intersection, erased explicit `enabled: Some(false)` states in permission merges, `RequirementsExecPolicy` fingerprint collisions and protocol-conflated network preservation in `execpolicy-rules`, wrapper-flag bypasses (`sudo -u`, `sudo --`, `env -u`, `env -S`, `command`, `exec`) around `ForcedRm` command rejection, and multi-spec chunk-split violations in `InlineHiddenTagParser`. Paired proofs establish the repaired invariants, semilattice laws, truncation offset monotonicity, and `HeadTailBuffer` accounting identities alongside a standalone [C++17 companion suite](entries/codex-runtime-audit/verify/) and [witness report](entries/codex-runtime-audit/FINDINGS_AND_WITNESSES.md).

---

## Cryptography & Hash Function Analysis

### [Step-Reduced and RFC 1320 Padded MD4 Preimage Theorems](entries/md4-preimage-theorems/)
- **Library:** `MD4Preimage` (**174 public proofs**)
- **Abstract:** Formalizes the RFC 1320 MD4 compression and length-padded hash specification (verifying `IV_std` identities and all seven Appendix A.5 48-step test vectors) across both feed-forward and non-feed-forward truncation conventions, together with five constructive preimage theorems up to 45 of 48 steps. At 39 steps, proves equivalence between a 5-stage Kogge–Stone parallel-prefix borrow circuit and the 32-bit sequential borrow recurrence, establishes the exact bit-level feasibility criterion for the coupled two-word Round-2 core, and proves soundness, injectivity, and surjectivity of its `(u, v)` submask parameterization alongside exact 39-step closure. Moving register pins into three stride-4 columns of Round 1 yields necessary-and-sufficient (`↔`) 40–44-step single-loop subspace closure and zero-cross-term 45-step meet-in-the-middle decoupling at step 28. Establishes little-endian byte round-trip and 55-byte / 119-byte RFC 1320 padding block equivalences, proving full padded preimage theorems at 40 steps (single-block, 55 bytes) and 45 steps (two-block, 119 bytes), and evaluates six concrete benchmark preimage witnesses with `N ± 1` negative controls directly in the Lean kernel.

---

## Recommender Systems

### [Candidate Isolation, Ranking and Graph Mass in the X Recommendation Algorithm](entries/x-recommendation-algorithm/)
- **Library:** `XAlgoAudit` (**438 public proofs**)
- **Abstract:** Audits `xai-org/x-algorithm` at `303c941`. The library establishes reindexing invariance for isolated attention, a determinant formula for completed greedy factorizations and an exact graph mass loss identity. Counterexamples cover mixed history tiles, an indefinite similarity matrix, positional score misalignment, repeated deletion markers and approximate cosine inflation. Further results characterize stable visibility ties, signed expiry and isotonic pooling. The [witness report](entries/x-recommendation-algorithm/FINDINGS_AND_WITNESSES.md) connects the models to pinned source lines and [C++17 tests](entries/x-recommendation-algorithm/verify/).

---

## Computer Arithmetic & Hardware Architecture

### [Tundra Kernel Contracts, Counterexamples, and Numerical Stability](entries/tundra-kernel-contracts/)
- **Library:** `TundraAudit` (**777 proofs** including 17 private helpers)
- **Abstract:** Audits `alesha-pro/Tundra` v0.2.2 at `bfecf60`. The formal models give signed 32-bit overflow witnesses for routed LoRA, a bijective 64-bit grid-stride repair, GGUF schema counterexamples and exact shared-memory bank permutations. They establish batch invariance without associativity, characterize the proposal law required by speculative sampling and bound recurrent drift for a fixed contractive gain. Further results cover TF32 ranking margins, Q64 rotary phase arithmetic, BF16 rounding and a centered Hoeffding bound for softmax KL divergence. The [companion report](entries/tundra-kernel-contracts/METAL_AND_HOST_VERIFICATION.md) records 48/48 Metal parity cases on both builds and 5,507 modular host assertions on the patched tree.

### [MultiFloat Arithmetic, Bug Discovery, and Tensor Core Theory](entries/multifloat-arithmetic/)
- **Library:** `MfAudit` (**363 proofs** + Ampere `sm_80` Tensor Core kernel package under `Apache-2.0`)
- **Abstract:** Formally verifies piecewise-uniform `MultiFloat` lattice decoding (for positive `R, H` and positive step extensions, auditing Zenodo `25727245`), narrow multipliers, accumulator bit-width envelopes (Tables 1, 2, and final signed widths of Table 4), row-scale spacing (`2048/63487 ≤ ΔQ/Q ≤ 1/12`), and exact-integer tile-permutation reproducibility. Uncovers and formally proves a **64-bit unsigned integer wraparound defect** in `bsmf/mf16.hpp` (`rshift_nearest`, `MfAudit.Kernel.shiftOverflow`), where an attainable `BSMF6 × MF8-A` row witness (`n = 2^71 - 32`) wraps `q = 2^64 - 1` upon increment modulo `2^64` to `0` instead of cap `2^40`, causing `round_mf16` to return `0` at `E = -7` (and `8704` via second-pass wraparound at `E = -6`) instead of saturation `32767`. Extends the theory to 5-bit scale mantissas (`S_min = 26` sharp Barrett threshold over natural inputs `0 ≤ a < 2^21`, single witness `μ = 21, a = 2,097,143` refuting all `S ≤ 25`), classifies all four even `MF5-U` grids (identifying `H = 2, R = 8` as optimal and uniquely admissible at `B = 16` under `Int16` `XMAD` cast limits), proves a signed 16-bit overflow at `B = 32` for the alternate `(1,1,2,2)` `MF4` grid alongside its exact rational cubic-mixture crossover `α = 128000 / 513911` (`0 ≤ α ≤ 1`), establishes the sharp consecutive-integer (`N · K_a · K_b ≤ 2^24`) 4-pass `FP8 E4M3 → FP32` sufficient-condition cutoff `N = 506` for `MF8 × MF8`, and proves 32-bank conflict-free XOR swizzle separation and in-bounds injectivity of the `m16n8k32` PTX register-fragment maps.

---

## Algebra & Real Analysis

### [Total Rational Wheel Arithmetic (`WheelQ`) and `ε`-Regularization Limits](entries/wheel-rational-arithmetic/)
- **Library:** `ZeroDiv` (**173 proofs**)
- **Abstract:** Constructs Carlström's rational wheel $\mathrm{WheelQ} = \mathbb{Q} \cup \lbrace \infty, \bot \rbrace$ (Carlström, *Math. Struct. Comp. Sci.* **14**(1), 2004) with unsigned projective infinity `∞ = a / 0` (`a ≠ 0`), absorbing indeterminate `⊥ = 0 / 0`, total involutive inversion `(x⁻¹)⁻¹ = x`, unconditional product inversion `(xy)⁻¹ = x⁻¹ y⁻¹`, and commutative monoid structures on both `+` and `*`. Establishes unconditional identities (Laws 6, 8, and Carlström's `+ 0 * c` wheel identities), exact necessary-and-sufficient (`↔`) applicability criteria (pointwise and universal for Laws 1–2, universal in the multiplier for Laws 3 and 7, pointwise for Laws 4 and 9), two sufficient regimes for common-denominator fraction addition `a/b + c/d = (ad+bc)/(bd)` (Law 5, including all finite `a, b, c, d ∈ ℚ` even when `b = 0` or `d = 0`), and certified counterexamples refuting the seven non-universal laws. Formalizes four invalid-rewrite divergence examples (blocking the `(5 * 0) / 0 = (9 * 0) / 0 ⇝ 5 = 9` sophism) and compares algebraic totalization against real-variable denominator-shift `a / (b + ε)` and Tikhonov `(a b) / (b^2 + ε^2)` surrogates as `ε → 0`.

---

## Quantum Information & Differential Equations

### [Formal Audit, Counterexamples, and Mathematical Extensions of Three Quantum and Physics Preprints](entries/quantum-measurement-audits/)
- **Library:** `SageAudit` (**410 proofs**: `406` public + `4` private helpers)
- **Abstract:** Formalizes and stress-tests the mathematical models of three physics preprints (Zenodo `20749928`, `20751891`, `20752067`). (1) Proves equality between distinct occupied energy count and Schmidt rank for diagonal non-degenerate bipartite states, paired with two normalized two-qubit counterexamples showing that energy non-degeneracy on $\mathrm{supp}(C)$ cannot be omitted (`degenerate_bell`) and that matching counts do not imply diagonality in the chosen basis (`rotated_counterexample`). (2) Certifies arithmetic incompatibilities when substituting a printed visibility table into CKW-style and Toner–Verstraete expressions, proves zero expectation $\mathrm{Tr}[((S \otimes I_2) \otimes M)\rho] = 0$ for any `8×8` density state $\rho$ with full singlet support on $(0, 2)$ and any traceless $S$ on qubit `0`, and constructs a four-qubit parallel-singlet model satisfying an exact signed-coherence witness balance and four-spin parity closure $\langle X^{\otimes 4}\rangle = V_{02} V_{13} = e^{-2(g_0+g_1+g_2+g_3)}$. (3) Derives the rational CHSH mirror tilt score $S = 2 + \frac{4t(V-t)}{1+t^2}$ and, for $t > 0$, the exact violation window $S > 2 \iff t < V$ (so every $V > 0$ violates the classical bound under tilted detector axes), alongside the orthogonal-unit-axis bound $|E_V| \le (1-V)/2$ for $0 \le V \le 1$. (4) Refutes and characterizes the diagonal two-mode Eq. (4) (`↔ a = 0` for `b ≠ 0`), provides a trace-preserving two-branch repair of Eq. (5) and a projected-branch norm bound for Corollary 1, proves pure-state collisions for the qubit channel $Q = \mathrm{diag}(1,0), U = I_2$ and conditional density-state collisions $J\rho J^\dagger \ne \rho$ in arbitrary finite dimension via reflection $J = U^\dagger(2Q - I)U$ whenever inter-branch coherence is nonzero, characterizes append-only real reduced register rank growth ($r' = r + 1 \iff p > 0$), and proves the two-step survival fluctuation identity $(1 - \bar p)^2 - P_2 = (p_0 - p_1)^2 / 4$. (5) Proves the sharp cubic fold inequality $R^2(R_{\ast} - R) \le \frac{4}{27} R_{\ast}^3$ ($R > 0, R_{\ast} \ge 0$) and establishes a dynamic **finite-time cutoff theorem** ($\exists t > 0, R(t) = R_{\min}$) for continuous trajectories $R(0) > R_{\min} > 0$ that remain uniformly upper-bounded by $R_{\max}$ and satisfy $M a + \Gamma v + V'(R) = 0$ ($M, K > 0, \Gamma \ge 0, A/K > \frac{4}{27} R_{\ast}^3$) while above $R_{\min}$, for any initial velocity sign $v(0)$.
