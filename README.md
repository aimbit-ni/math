# Formalized Mathematics, Specification Audits, and Counterexamples in Lean 4

A living collection of **5,145 proofs across ten entries** covering kernel-verified mathematical developments, formal specification audits, bug discoveries, and counterexamples in **Lean 4 (`v4.33.1`) / Mathlib**.

Every development in [`entries/`](entries/) compiles in stock Lean 4 with **zero `sorry`** (enforced at build time via `-E hasSorry`), **zero custom axioms** (only Lean's standard `{propext, Classical.choice, Quot.sound}`), and **no compiler-trust shortcuts** (`native_decide` / `bv_decide`). Entries are maintained as active developments that can be expanded with new modules and theorems over time, sharing a single root Lake workspace so dependencies are fetched once.

- **Full thematic catalogue & abstracts:** [`CONTENTS.md`](CONTENTS.md)
- **Chronological log (`[New]` & `[Extended]`):** [`HISTORY.md`](HISTORY.md)

---

## Selected Highlights

- **[Kernel Identifiability, Adapter Stitching, and Weight-Space Gauge Quotients for the Platonic Representation Hypothesis](entries/platonic-representations/)** *(Machine Learning & Representation Theory · **1,325 proofs**)* — Proves that equal kernels and $d$ spanning anchors determine a unique orthogonal map between two representations on every input, and that exact whitening reduces a multitask linear relation from $\mathrm{GL}_d$ to $O(d)$. Establishes observable-law PMI agreement on positive-co-occurrence pairs under bijective views, cross-dimensional adapter error bounds, `SwiGLU` permutation-diagonal gauge symmetries with midpoint collapse and quadratic multi-LoRA remainder bounds, a tie-free family with exact mutual-kNN overlap $1$ and $O(1/\sqrt{n-1})$ vanishing linear CKA, and spectral mode-gain duality alongside skip-stream repair traps and superposition nullspaces.
- **[Shuffles, Async Copies and Tensor Core Layouts of the PTX Simulator ptx-sim](entries/ptx-sim-verification/)** *(Computer Arithmetic & GPU Architecture · **807 proofs**)* — Audits [`aimbit-ni/ptx-sim`](https://github.com/aimbit-ni/ptx-sim) from `v0.1.0` (`9d59ac9`) through `v0.2.0` (`24b8292`) to `v0.2.1` (`e8f4ba5911362c28804f83b75e154d046b041c19`) across four pure Lean 4 modules with zero external imports: proves Tensor Core `mma.sync` fragment bijections (`m16n8k16/32/64`, with the INT8 and the FP16/BF16 packing of `m16n8k16`), 32B/64B XOR shared-memory bank conflict freedom and `wavefront_replays` bounds, equivalence of all four `shfl.sync` modes with the 5-bit `b[4:0]` PTX ISA pseudocode, `Int32` dot-product non-overflow across all 12 INT8/INT4 `mma.sync` shapes, exact binary32 decoding for `FP16` (including subnormals), `BF16`, `E4M3FN` and `E5M2`, and inductive safety of a two-stage double-buffered `cp.async` pipeline for arbitrary thread and tile counts including zero tiles, where every step also passes the simulator's write and `wait_group(0..7)` checks, paired with 21 witnesses for five `v0.1.0` defects, their `v0.2.0` repairs, the wait-count bound added in `v0.2.1`, one remaining reader-first detector boundary, and standalone C++17 tests.
- **[Candidate Isolation, Ranking and Graph Mass in the X Recommendation Algorithm](entries/x-recommendation-algorithm/)** *(Recommender Systems · **438 proofs**)* — Proves candidate isolation under a history-plus-self mask and identifies a mixed attention tile that violates it. A cosine cutoff gives a similarity determinant of −1, and off-graph teleport weights reduce a two-user reputation update to total mass 0.7. Includes standalone C++17 tests.
- **[Step-Reduced and RFC 1320 Padded MD4 Preimage Theorems](entries/md4-preimage-theorems/)** *(Cryptography & Hash Functions · **174 proofs**)* — Formalizes the RFC 1320 MD4 specification (with all 7 Appendix A.5 test vectors) and proves five constructive preimage theorems up to 45 of 48 steps under `IV_std`: a 5-stage Kogge–Stone parallel-prefix borrow recurrence and bijective `(u, v)` submask parameterization at 39 steps, 11-pin Round-1 column alignment at 40–44 steps, Step-28 meet-in-the-middle decoupling at 45 steps, full RFC 1320 length-padded 55-byte (40-step) and 119-byte (45-step) message inversion, and six kernel-checked benchmark preimages.
- **[Splicing, Sandbox Boundaries and Policy Preservation in the OpenAI Codex Runtime](entries/codex-runtime-audit/)** *(Software Systems & Security Policy · **105 proofs**)* — Audits `openai/codex` at `cfbdbdc` across six pure Lean 4 modules: uncovers line-0 and EOF misplacements in `apply-patch`, RFC 6052 NAT64 and `?*`/`*?` wildcard bypasses in `network-proxy`, dropped `{a,b}` and `\`-escaped deny-read globs during sandbox permission intersection, `RequirementsExecPolicy` approval-cache fingerprint collisions and protocol-conflated network preservation, `ForcedRm` wrapper bypasses (`sudo -u`/`--`, `env -u`/`-S`, `command`, `exec`), and multi-spec `InlineHiddenTagParser` chunk-split violations, proving the repaired invariants alongside standalone C++17 tests.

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
