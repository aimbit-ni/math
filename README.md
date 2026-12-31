# Formalized Mathematics, Specification Audits, and Counterexamples in Lean 4

A living collection of **4,338 proofs across nine entries** covering kernel-verified mathematical developments, formal specification audits, bug discoveries, and counterexamples in **Lean 4 (`v4.33.1`) / Mathlib**.

Every development in [`entries/`](entries/) compiles in stock Lean 4 with **zero `sorry`** (enforced at build time via `-E hasSorry`), **zero custom axioms** (only Lean's standard `{propext, Classical.choice, Quot.sound}`), and **no compiler-trust shortcuts** (`native_decide` / `bv_decide`). Entries are maintained as active developments that can be expanded with new modules and theorems over time, sharing a single root Lake workspace so dependencies are fetched once.

- **Full thematic catalogue & abstracts:** [`CONTENTS.md`](CONTENTS.md)
- **Chronological log (`[New]` & `[Extended]`):** [`HISTORY.md`](HISTORY.md)

---

## Selected Highlights

- **[Kernel Identifiability, Adapter Stitching, and Weight-Space Gauge Quotients for the Platonic Representation Hypothesis](entries/platonic-representations/)** *(Machine Learning & Representation Theory · **1,325 proofs**)* — Proves that equal kernels and $d$ spanning anchors determine a unique orthogonal map between two representations on every input, and that exact whitening reduces a multitask linear relation from $\mathrm{GL}_d$ to $O(d)$. Establishes observable-law PMI agreement on positive-co-occurrence pairs under bijective views, cross-dimensional adapter error bounds, `SwiGLU` permutation-diagonal gauge symmetries with midpoint collapse and quadratic multi-LoRA remainder bounds, a tie-free family with exact mutual-kNN overlap $1$ and $O(1/\sqrt{n-1})$ vanishing linear CKA, and spectral mode-gain duality alongside skip-stream repair traps and superposition nullspaces.
- **[Relativistic Light Cones, Absorbing Dark-Forest Dynamics, and Engine Contracts in Legacy of Stars](entries/legacy-of-stars/)** *(Markov Chains, Game Theory & Simulation Contracts · **573 proofs**)* — Audits `mikhashev/legacy-of-stars-2` at `ca8b95e0` across six modules: computes exact rational Gaia DR3 near-sky civilization priors ($> 1 - 10^{-9}$ within 60 LY), proves an ark-seeding existence dichotomy for spacefaring intelligence at `0.12c` alongside the 40-generation Great Filter survival split ($> 97.2$% vs $< 2$%), establishes unique stationary absorption of the conditional strategy Markov chain into deceptive `LBA` predators (`57.51%` peaceful majority under reversible `"LBA": "LB"` repair), and isolates superluminal `2d` fleet-detection leaks, the exact `5158061 / 9603000` WOW! `177 AD` emission paradox, `20%..29%` Swan-song AP/oracle traps, `0-AP` post-biological recon leaks, FIFO `60–160` LY discovery starvation, and the `51/100` planetary defense survival threshold, proving repaired contracts with standalone Python tests.
- **[Splicing, Sandbox Boundaries and Policy Preservation in the OpenAI Codex Runtime](entries/codex-runtime-audit/)** *(Software Systems & Security Policy · **105 proofs**)* — Audits `openai/codex` at `cfbdbdc` across six pure Lean 4 modules: uncovers line-0 and EOF misplacements in `apply-patch`, RFC 6052 NAT64 and `?*`/`*?` wildcard bypasses in `network-proxy`, dropped `{a,b}` and `\`-escaped deny-read globs during sandbox permission intersection, `RequirementsExecPolicy` approval-cache fingerprint collisions and protocol-conflated network preservation, `ForcedRm` wrapper bypasses (`sudo -u`/`--`, `env -u`/`-S`, `command`, `exec`), and multi-spec `InlineHiddenTagParser` chunk-split violations, proving the repaired invariants alongside standalone C++17 tests.
- **[Step-Reduced and RFC 1320 Padded MD4 Preimage Theorems](entries/md4-preimage-theorems/)** *(Cryptography & Hash Functions · **174 proofs**)* — Formalizes the RFC 1320 MD4 specification (with all 7 Appendix A.5 test vectors) and proves five constructive preimage theorems up to 45 of 48 steps under `IV_std`: a 5-stage Kogge–Stone parallel-prefix borrow recurrence and bijective `(u, v)` submask parameterization at 39 steps, 11-pin Round-1 column alignment at 40–44 steps, Step-28 meet-in-the-middle decoupling at 45 steps, full RFC 1320 length-padded 55-byte (40-step) and 119-byte (45-step) message inversion, and six kernel-checked benchmark preimages.
- **[Candidate Isolation, Ranking and Graph Mass in the X Recommendation Algorithm](entries/x-recommendation-algorithm/)** *(Recommender Systems · **438 proofs**)* — Proves candidate isolation under a history-plus-self mask and identifies a mixed attention tile that violates it. A cosine cutoff gives a similarity determinant of −1, and off-graph teleport weights reduce a two-user reputation update to total mass 0.7. Includes standalone C++17 tests.

*(See [`CONTENTS.md`](CONTENTS.md) for all entries.)*

---

## Independent Verification (Stock Lean 4)

Requires [`elan`](https://github.com/leanprover/elan) (selects `leanprover/lean4:v4.33.1` via [`lean-toolchain`](lean-toolchain)), `git`, `bash`, and `python3`:

```bash
# 1. Fetch precompiled Mathlib cache once (do not run `lake update`)
lake exe cache get

# 2. Verify all proofs across all entries in the Lean 4 kernel (-E hasSorry)
lake build

# 3. Audit the compiled kernel Environment (all TheoremVal and DefinitionVal constants,
#    including private declarations) and 1:1 coverage of every entry's Axioms.lean manifest:
bash scripts/verify_all.sh --axioms-only
```

---

## Licensing & Citation

- **License:** All Lean 4 formalizations, documentation, and verification scripts are released under the **MIT License** ([`LICENSE`](LICENSE)). The companion Ampere `sm_80` C++/CUDA header directory [`entries/multifloat-arithmetic/sm80_mma/`](entries/multifloat-arithmetic/sm80_mma/) derives from and interoperates with upstream *MultiFloat* (`Apache-2.0`) and is distributed under **Apache License 2.0** (see its bundled [`LICENSE-APACHE`](entries/multifloat-arithmetic/sm80_mma/LICENSE-APACHE) and [`NOTICE`](entries/multifloat-arithmetic/sm80_mma/NOTICE)).
- **Tundra companions:** The [entry license](entries/tundra-kernel-contracts/LICENSE) and the original MIT notices for [Tundra](entries/tundra-kernel-contracts/sim/include/tundra/LICENSE) and [ptx-sim](entries/tundra-kernel-contracts/sim/include/ptx_sim/LICENSE) accompany the source.
- **Citation:** Each entry directory contains its own BibTeX block. To cite the collection as a whole, see [`CITATION.cff`](CITATION.cff) and include the commit SHA:

```bibtex
@misc{ioannidis2026math,
  author       = {Ioannidis, Nikolaos},
  title        = {Formalized Mathematics, Specification Audits, and Counterexamples in {Lean 4}},
  year         = {2026},
  publisher    = {GitHub},
  howpublished = {\url{https://github.com/aimbit-ni/math}}
}
```
