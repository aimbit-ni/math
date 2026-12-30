# Step-Reduced and RFC 1320 Padded MD4 Preimage Theorems (`MD4Preimage`)

Kernel-verified Lean 4 formalization of the RFC 1320 MD4 message-digest specification ([Rivest, RFC 1320, 1992](https://www.rfc-editor.org/rfc/rfc1320)) and five constructive preimage theorems for step-reduced and Merkle–Damgård padded MD4 up to 45 of 48 steps under the standard initialization vector `IV_std`. The library contains **174 verified proofs** in **Lean 4 (`v4.33.1`) / Mathlib**, using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `native_decide`, and zero `bv_decide`.

Companion C11 / ARM64 NEON reference solvers, standalone Python verifier `verify.py`, and preimage test-vector archive: **[aimbit-ni/md4-step-reduced-preimages](https://github.com/aimbit-ni/md4-step-reduced-preimages/tree/a6e682a8)** (commit `a6e682a8`).

---

## Module Overview

| Module | Proofs | Scope |
|---|---:|---|
| [`MD4Preimage/Spec.lean`](MD4Preimage/Spec.lean) | **77** | 32-bit word primitives, `Q`-register step and message-isolation algebra, RFC 1320 length padding, `IV_std` identities, and all 7 Appendix A.5 48-step test vectors |
| [`MD4Preimage/N39Borrow.lean`](MD4Preimage/N39Borrow.lean) | **58** | Theorem 1: 5-stage Kogge–Stone parallel-prefix borrow recurrence, exact 32-bit `(Q_15, Q_13)` feasibility criterion, bijective `(u, v)` submask parameterization, and 39-step closure |
| [`MD4Preimage/Round1Subspace.lean`](MD4Preimage/Round1Subspace.lean) | **12** | Theorems 2 & 3: 40–44-step 11-pin Round-1 subspace consistency (with and without Davies–Meyer feed-forward) and 45-step Step-28 meet-in-the-middle decoupling |
| [`MD4Preimage/PaddedRFC1320.lean`](MD4Preimage/PaddedRFC1320.lean) | **26** | Theorems 4 & 5: little-endian byte round-trip lemmas, 55-byte / 119-byte RFC 1320 block equivalences, single-block 40-step padded inversion, and two-block 45-step padded inversion |
| [`MD4Preimage/Witnesses.lean`](MD4Preimage/Witnesses.lean) | **1** | End-to-end kernel verification of all six concrete preimage witnesses for benchmark target `T^(0)` together with `N - 1` and `N + 1` negative controls |
| **Total** | **174** | **174 public source proofs and 0 private helpers** |

[`Axioms.lean`](Axioms.lean) contains an explicit `#print axioms` check for each of the 174 exported theorems, verified for 1:1 coverage by [`scripts/verify_all.sh`](../../scripts/verify_all.sh).

---

## Key Mathematical & Cryptanalytic Results

### 1. RFC 1320 Specification and Two-Convention Truncation Bridge (`MD4Preimage.Spec`)

`md4Compress N dm iv M` formalizes `N`-step MD4 compression over `BitVec 32` under both output conventions studied in the step-reduced literature:
- `dm = false` (compression without feed-forward, matching the SAT-based 39-step benchmarks of De, Kumarasubramanian, and Venkatesan, *SAT 2007*, [DOI `10.1007/978-3-540-72788-0_36`](https://doi.org/10.1007/978-3-540-72788-0_36), and Semenov, Otpuschennikov, Gribanova, Zaikin, and Kochemazov, *Log. Methods Comput. Sci.* **16**(1), 2020, [DOI `10.23638/LMCS-16(1:29)2020`](https://doi.org/10.23638/LMCS-16(1:29)2020));
- `dm = true` (Davies–Meyer feed-forward, used for Merkle–Damgård chaining and full RFC 1320 padded hashing `md4Padded`).

`rfc1320_spec_and_iv_std_conformance` verifies the five algebraic identities of `IV_std` (`A_0 + C_0 = -1`, `B_0 + D_0 = -1`, `D_0 = ~~~B_0`, `B_0 ||| C_0 = -1`, `IF B_0 C_0 D_0 = C_0`) alongside all seven full 48-step test vectors from RFC 1320 Appendix A.5 (`""` through the 80-byte numeric message). `md4Compress_eq_iff` and `runFwd_peelBwd` prove exact equivalence between forward `Q`-window evaluation and backward Round-3 register peeling (`peelBwd`).

### 2. Parallel-Prefix Borrow Filtering and Bijective 39-Step Parameterization (`MD4Preimage.N39Borrow`)

On the shifted Round-2 constant subspace (`Q_16 = Q_17 = Q_18 = c`), the coupled two-register Round-2 core
`Q_13 = U - MAJ c Q_15 Y` and `MAJ Q_15 Y Q_13 = V` (`n39CoreSolves`) is resolved without SAT search:
- **Kogge–Stone borrow circuit (`thm1_ksBorrow_eq_recBorrow`):** Proves that the 5-stage parallel-prefix circuit `ksBorrow U V` (Kogge and Stone, *IEEE Trans. Comput.* **C-22**(8), 1973, [DOI `10.1109/TC.1973.5009159`](https://doi.org/10.1109/TC.1973.5009159)) equals the 32-step sequential borrow recurrence `recBorrow U V` and satisfies the bit-level fixed-point equation `b = ((G ||| (P &&& b)) <<< 1)` for `G = ~~~U &&& V` and `P = ~~~U ||| V`.
- **Exact 32-bit feasibility (`thm1_core_feasibility_iff`):** Proves `(∃ Q15 Q13, n39CoreSolves sys Q15 Q13) ↔ ksFilterOk sys`, where `ksFilterOk sys` tests `(V ^^^ Y) &&& (U ^^^ V ^^^ c ^^^ ksBorrow U V) = 0#32`.
- **Bijective `(u, v)` submask parameterization (`thm1_param_sound`, `thm1_param_injective`, `thm1_param_surjective`):** Proves that submask pairs `u ⊆ F_free sys`, `v ⊆ F_br sys` parameterize the exact solution set `(Q15_of sys u v, Q13_of sys v)` bijectively.
- **39-step closure (`thm1_n39_closure_iff`):** Whenever `ksFilterOk` holds and `(u, v)` are valid submasks, the reconstructed block `M` satisfies `md4Compress 39 dm iv M = T ↔ Q27 + M15 = rotr32 cand.Q31 13 - cand.c - K2`.

### 3. Stride-4 Round-1 Column Pinning at 40–45 Steps (`MD4Preimage.Round1Subspace`)

Moving all register pins out of Round 2 and into eleven Round-1 registers in `{0, -1}` across Columns 0, 1, and 2 confines all four unknown message words `{M_3, M_7, M_11, M_15}` to Column 3 (read in Round 2 only at steps 28–31 and in Round 3 only at steps 44–47):
- **40–44-step single-loop consistency (`thm2_n40_44_subspace_iff`):** For every `N` with `40 ≤ N ∧ N ≤ 44`, ` dm : Bool`, `iv T : State`, and candidate `(Q_14, Q_15)`, `buildM_N` reproduces `(Q_12, Q_13, Q_14) = (0, -1, Q_14)` after step 14 and satisfies `M15_R2 = M15_R1 ↔ md4Compress N dm iv M = T`.
- **45-step Step-28 meet-in-the-middle decoupling (`thm3_n45_step28_mitm_iff`):** Defining the forward key `phiFwd iv Q14 Q15` (independent of `M_3` and `T`) and backward key `phiBwd dm iv T Q14 M3` (independent of `Q_15`), any step-28 match `phiFwd iv cand.Q14 cand.Q15 = phiBwd dm iv T cand.Q14 cand.M3` satisfies `md4Compress 45 dm iv M = T ↔ M15_R2 = M15_R1`.

### 4. Full RFC 1320 Length-Padded Preimage Theorems (`MD4Preimage.PaddedRFC1320`)

`md4Padded_55_of_block` and `md4Padded_119_of_blocks` prove that serializing a 55-byte single-block message (with `M_13 >>> 24 = 0x80`, `M_14 = 440`, `M_15 = 0`) or a 119-byte two-block message (with `M_13^(2) >>> 24 = 0x80`, `M_14^(2) = 952`, `M_15^(2) = 0`), applying `rfc1320Pad`, and re-parsing 64-byte little-endian blocks recovers the exact compression blocks:
- **Single-block 55-byte padded 40-step inversion (`thm4_pad40_55byte_inversion`):** Under `(Q_13 &&& ~~~c_12) = 0`, `M_13 >>> 24 = 0x80`, and the step-1 closing identity `Q_1 = rotl32 (IV_std.D + (IV_std.B ||| IV_std.C) + M_1) 7`, `buildPad40` outputs a 55-byte message `msg55` satisfying `msg55.length = 55 ∧ md4Padded 40 msg55 = T`.
- **Two-block 119-byte padded 45-step inversion (`thm5_pad45_119byte_inversion`):** Whenever `(Q_11^fwd &&& 0x40) = 0`, `pad45Q27Fwd = pad45Q27Bwd`, `Q_11 = Q_11^fwd`, and Block 1 maps `IV_std` to a symmetric chaining state `(A_1, B_1, C_1, C_1)` at 45 Davies–Meyer steps, the 119-byte message `msg119 = blockToBytes64 M1 ++ blockToBytes55 M2` satisfies `msg119.length = 119 ∧ md4Padded 45 msg119 = T`.

### 5. Scope and Modeling Boundaries

The Lean theorems prove algebraic soundness and necessary-and-sufficient (`↔`) subspace closure over exact 32-bit modular arithmetic (`BitVec 32`). Two modeling boundaries apply:
1. Expected search complexities in the companion paper treat each 32-bit closing residual as uniform over `BitVec 32`; unconditional existence of a preimage within the pinned subspace for every `(iv, T)` pair is not claimed. For concrete benchmark target `T^(0)`, `section7_T0_all_six_witnesses_verified` certifies explicit witnesses across all six settings directly in the Lean kernel.
2. These single-column Round-1 constructions stop at 45 steps (and at 40 steps for single-block padded MD4, where `M_15 = 0` shifts the unpinned column to Column 1 `{M_1, M_5, M_9, M_13}`) because step 45 introduces a second unpinned Column-3 word (`M_11` alongside `M_3`) into Round 3. Full 48-step MD4 preimage security is unaffected.

---

## Verification

Run from the `aimbit-ni/math` repository root (`leanprover/lean4:v4.33.1`):

```bash
lake exe cache get
lake build MD4Preimage
bash scripts/verify_all.sh entries/md4-preimage-theorems
```

---

## Open Directions

- **Exact fiber cardinality over `(u, v)` submasks:** Formalize the finite-set cardinality identity `|{p : SubmaskPair | isSubmask p.u (F_free sys) ∧ isSubmask p.v (F_br sys)}| = 2^(popcount (F_free sys) + popcount (F_br sys))` from the proven injection `thm1_param_injective` and surjection `thm1_param_surjective`.
- **Two-column Round-3 coupling beyond 45 steps:** Formalize degree-of-freedom lower bounds for two-cone meet-in-the-middle partitions across steps 45–47 when two or more unpinned Column-3 words enter Round 3, and explore carry-shielded Round-2 bridge conditions for 46–48-step theoretical preimage models.
- **UTF-16LE / structured-payload constraints:** Characterize how fixed zero high bytes in short structured messages interact with Round-1 `IF` absorption and bit-level borrow propagation.

---

## Citation

```bibtex
@misc{ioannidis2026md4formal,
  author       = {Ioannidis, Nikolaos},
  title        = {Step-Reduced and {RFC 1320} Padded {MD4} Preimage Theorems in {Lean 4}},
  year         = {2026},
  howpublished = {\url{https://github.com/aimbit-ni/math/tree/main/entries/md4-preimage-theorems}}
}
```
