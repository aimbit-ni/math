# Addition & Revision Log

Chronological record of newly added developments (`[New]`) and substantive mathematical expansions of existing entry directories (`[Extended]`) in `aimbit-ni/math`.

## 2026-12-30

- **`[New]` [`x-recommendation-algorithm`](entries/x-recommendation-algorithm/)** (`XAlgoAudit`, **438 proofs**). Audits `xai-org/x-algorithm` at `303c941` across eight domain modules. Includes the Phoenix mixed-tile counterexample, DPP cutoff and graph mass loss witnesses, a source-level report and a standalone C++17 suite. The collection now contains **2,161 proofs in five entries**.
- **`[New]` [`tundra-kernel-contracts`](entries/tundra-kernel-contracts/)** (`TundraAudit`, **777 proofs**). Audits Tundra v0.2.2 across ten domain modules, including routed LoRA overflow, GGUF control vectors, speculative sampling, warp reductions, Gated DeltaNet, QSA and numerical error bounds. Includes the C++ simulator, positional benchmark and Apple M1 Max verification report. This brought the collection to **1,723 proofs in four entries**.

## 2026-12-29

- **`[New]` [`multifloat-arithmetic`](entries/multifloat-arithmetic/)** (`MfAudit`, **363 proofs**): specification audit of Zenodo `25727245`, formal proof of the 64-bit unsigned wraparound bug in `bsmf/mf16.hpp` (`rshift_nearest`), sharp `S_min = 26` 5-bit Barrett division threshold, complete `MF5-U` classification (`H = 2, R = 8`), sharp consecutive-integer (`≤ 2^24`) 4-pass `FP8 E4M3 → FP32` cutoff (`N = 506`), and `sm_80` Tensor Core swizzle/fragment injectivity theorems (companion `sm80_mma/` headers bundled under `Apache-2.0`).
- **`[New]` [`wheel-rational-arithmetic`](entries/wheel-rational-arithmetic/)** (`ZeroDiv`, **173 proofs**): Carlström's rational wheel $\mathbb{Q} \cup \lbrace \infty, \bot \rbrace$, unconditional monoid/inversion/wheel identities, `↔` applicability criteria, sufficient fraction-addition regimes and counterexamples across 9 algebraic laws, and real-variable shift vs. Tikhonov `ε`-regularization limit theorems.
- **`[New]` [`quantum-measurement-audits`](entries/quantum-measurement-audits/)** (`SageAudit`, **410 proofs**): formal audit, counterexamples, and repaired/extended theorems across Zenodo `20749928`, `20751891`, and `20752067` (Schmidt rank vs. energy levels, mixed-state singlet exclusion & 4-qubit $X^{\otimes 4}$ closure, CHSH mirror tilt window $S > 2 \iff t < V$ for $t > 0$, Kraus-channel classical record collisions & schedule fluctuation cost, and finite-time cutoff for uniformly upper-bounded damped membrane trajectories past $4/27$).
