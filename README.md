# Formalized Mathematics, Specification Audits, and Counterexamples in Lean 4

A living collection of **2,440 proofs across seven entries** covering kernel-verified mathematical developments, formal specification audits, bug discoveries, and counterexamples in **Lean 4 (`v4.33.1`) / Mathlib**.

Every development in [`entries/`](entries/) compiles in stock Lean 4 with **zero `sorry`** (enforced at build time via `-E hasSorry`), **zero custom axioms** (only Lean's standard `{propext, Classical.choice, Quot.sound}`), and **no compiler-trust shortcuts** (`native_decide` / `bv_decide`). Entries are maintained as active developments that can be expanded with new modules and theorems over time, sharing a single root Lake workspace so dependencies are fetched once.

- **Full thematic catalogue & abstracts:** [`CONTENTS.md`](CONTENTS.md)
- **Chronological log (`[New]` & `[Extended]`):** [`HISTORY.md`](HISTORY.md)

---

## Selected Highlights

- **[Splicing, Sandbox Boundaries and Policy Preservation in the OpenAI Codex Runtime](entries/codex-runtime-audit/)** *(Software Systems & Security Policy · **105 proofs**)* — Audits `openai/codex` at `cfbdbdc` across six pure Lean 4 modules: uncovers line-0 and EOF misplacements in `apply-patch`, RFC 6052 NAT64 and `?*`/`*?` wildcard bypasses in `network-proxy`, dropped `{a,b}` and `\`-escaped deny-read globs during sandbox permission intersection, `RequirementsExecPolicy` approval-cache fingerprint collisions and protocol-conflated network preservation, `ForcedRm` wrapper bypasses (`sudo -u`/`--`, `env -u`/`-S`, `command`, `exec`), and multi-spec `InlineHiddenTagParser` chunk-split violations, proving the repaired invariants alongside standalone C++17 tests.
- **[Step-Reduced and RFC 1320 Padded MD4 Preimage Theorems](entries/md4-preimage-theorems/)** *(Cryptography & Hash Functions · **174 proofs**)* — Formalizes the RFC 1320 MD4 specification (with all 7 Appendix A.5 test vectors) and proves five constructive preimage theorems up to 45 of 48 steps under `IV_std`: a 5-stage Kogge–Stone parallel-prefix borrow recurrence and bijective `(u, v)` submask parameterization at 39 steps, 11-pin Round-1 column alignment at 40–44 steps, Step-28 meet-in-the-middle decoupling at 45 steps, full RFC 1320 length-padded 55-byte (40-step) and 119-byte (45-step) message inversion, and six kernel-checked benchmark preimages.
- **[Candidate Isolation, Ranking and Graph Mass in the X Recommendation Algorithm](entries/x-recommendation-algorithm/)** *(Recommender Systems · **438 proofs**)* — Proves candidate isolation under a history-plus-self mask and identifies a mixed attention tile that violates it. A cosine cutoff gives a similarity determinant of −1, and off-graph teleport weights reduce a two-user reputation update to total mass 0.7. Includes standalone C++17 tests.
- **[Tundra Kernel Contracts, Counterexamples, and Numerical Stability](entries/tundra-kernel-contracts/)** *(Computer Arithmetic & GPU Hardware · **777 proofs**)* — Identifies signed 32-bit overflow in routed LoRA and disagreements between GGUF control-vector readers. Proves batch-invariant butterfly reductions, a conditional drift bound for Gated DeltaNet and ranking stability for QSA. Companion tests cover 7,480 simulated tiles, all $2^{32}$ FP32 inputs to BF16 conversion and 48 Metal parity cases on an Apple M1 Max.
- **[MultiFloat Arithmetic, Bug Discovery & Tensor Core Theory](entries/multifloat-arithmetic/)** *(Computer Arithmetic & GPU Hardware · **363 proofs**)* — Uncovers and formally proves a **64-bit unsigned wraparound defect** in upstream `bsmf/mf16.hpp` (`rshift_nearest` wrapping modulo $2^{64}$ to `0` instead of cap $2^{40}$, causing `round_mf16` to return `0` at `E = -7` and `8704` at `E = -6` instead of saturation `32767`); establishes the sharp `S_min = 26` 5-bit Barrett division threshold, optimal `MF5-U` (`H = 2, R = 8`), the sharp consecutive-integer ($\le 2^{24}$) 4-pass `FP8 → FP32` cutoff `N = 506`, and 32-bank conflict-free `sm_80` Tensor Core swizzle/fragment injectivity.

*(See [`CONTENTS.md`](CONTENTS.md) for all seven entries, including [`wheel-rational-arithmetic`](entries/wheel-rational-arithmetic/) and [`quantum-measurement-audits`](entries/quantum-measurement-audits/).)*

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
