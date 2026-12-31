# Shuffles, Async Copies and Tensor Core Layouts of the PTX Simulator ptx-sim (`PtxSim`)

A formal audit of **[aimbit-ni/ptx-sim](https://github.com/aimbit-ni/ptx-sim)**, a header-only C++17 simulator for NVIDIA PTX warp code, from [`v0.1.0` (`9d59ac9`)](https://github.com/aimbit-ni/ptx-sim/tree/9d59ac9b7f13a145fd0a51fa9265739cce2a94a5) through [`v0.2.0` (`24b8292`)](https://github.com/aimbit-ni/ptx-sim/tree/24b8292ab32a74de2e4517e6be94e3104e5cc672) to [`v0.2.1` (`e8f4ba5911362c28804f83b75e154d046b041c19`)](https://github.com/aimbit-ni/ptx-sim/tree/e8f4ba5911362c28804f83b75e154d046b041c19). The library contains **807 verified proofs** in pure Lean 4 `v4.33.1` with zero imports per leaf module. All proofs use only standard Lean axioms, with no `sorry`, `admit`, `native_decide` or `bv_decide`.

Three modules prove what the repaired release is meant to guarantee. The fourth gives concrete witnesses for five defects of `v0.1.0`, each next to the behavior of `v0.2.0`, and for one defect that `v0.2.1` repaired. The [witness report](FINDINGS_AND_WITNESSES.md) links every finding to pinned source lines and states where the detector still stays silent. A [C++17 suite](verify/) runs the same scenarios on the unmodified `v0.2.1` header.

The simulator and this audit have the same author. Both are released under the [MIT License](LICENSE).

## Module Overview

| Module | Proofs | Headline | Helper | Scope |
|---|---:|---:|---:|---|
| [`PtxSim/LayoutVerify.lean`](PtxSim/LayoutVerify.lean) | **23** | 21 | 2 | Register fragments of `mma.sync`, transpose, XOR swizzles |
| [`PtxSim/ArithVerify.lean`](PtxSim/ArithVerify.lean) | **406** | 85 | 321 | `shfl.sync`, integer dot products, small-float decoders, `lop3`, funnel shifts, bank counters |
| [`PtxSim/PipelineVerify.lean`](PtxSim/PipelineVerify.lean) | **357** | 102 | 255 | `cp.async` groups, hazard detection, checked execution, double buffering, incomplete warps |
| [`PtxSim/Counterexamples.lean`](PtxSim/Counterexamples.lean) | **21** | 21 | 0 | Defects of `v0.1.0` and `v0.2.0` and their repairs |
| **Total** | **807** | **229** | **578** | **807 public source proofs and 0 private helpers** |

An automated audit of the call graph makes the split. Headline covers documented results, results that nothing else calls, long proofs and lemmas that many proofs rest on. Many of the 229 are structural steps, so the sections below name the actual claims. [`Axioms.lean`](Axioms.lean) checks **814 exported theorem constants** exactly once each: the 807 source proofs and the seven field projections that Lean generates for the invariant `Pipeline.Inv`.

Theorem names below omit the prefix `PtxSim.Formal.`.

## Defects found in v0.1.0

| Defect | Effect in `v0.1.0` | Behavior of `v0.2.0` |
|---|---|---|
| `shfl.sync` used all 32 operand bits | An offset of 33 acted as out of range instead of as 1 | Reads only `b[4:0]` |
| Collective masks were trimmed to the live lanes | A full mask passed on a 5-lane tail warp | Raises an error |
| `cp.async` hazards were not tracked | A missing barrier or wait went unnoticed | Reports the read if the copy was issued before it |
| Shared-memory probes did not check pointers | A pointer below the base wrapped to an offset near 2^64 | Rejects null, low and misaligned pointers |
| Only the total of bank conflicts was available | 16 conflicts could look like 16 extra passes | Adds `wavefront_replays`, here 1 |

The third repair has a limit. The detector records landed copies but no reads. If the reading warp runs before the copy is issued, `v0.2.0` returns old data without an error (`Counterexamples.v020_reader_first_is_not_flagged`). Running a kernel under several schedules narrows this gap.

## Defect repaired in v0.2.1

The host functions `cp_async_wait_group(n)` and `cp_async_wait_group<N>()` rejected negative counts but had no upper bound in `v0.1.0` and `v0.2.0`. The device bridge of the same releases accepts only 0 to 7. A kernel with `cp_async_wait_group(8)` therefore ran in the simulator, although its device build fails to compile or traps. `v0.2.1` at `e8f4ba5911362c28804f83b75e154d046b041c19` checks `0..7` on both sides (`Counterexamples.v020_accepts_wait_group_8`, `Counterexamples.v021_wait_group_matches_ptx`).

The bound comes from the device bridge. The published [PTX ISA](https://docs.nvidia.com/cuda/parallel-thread-execution/) only calls the operand an integer constant.

## Fragment shapes of `m16n8k16`

The shape `m16n8k16` has two packings. INT8 uses half as many registers as the 16-bit formats, with twice as many elements in each.

| Element type | A, registers × elements per lane | B, registers × elements per lane | Theorems |
|---|---:|---:|---|
| INT8 | 2 × 4 | 1 × 4 | `m16n8k16Int8ABijection`, `m16n8k16Int8BBijection`, `m16n8k16Int8ACoverage`, `m16n8k16Int8BCoverage` |
| FP16, BF16 | 4 × 2 | 2 × 2 | `m16n8k16ABijection`, `m16n8k16BBijection`, `m16n8k16ACoverage`, `m16n8k16BCoverage` |

Over 32 lanes, both fill the 256 coordinates of the 16 × 16 matrix A and the 128 coordinates of the 8 × 16 matrix B exactly once.

## Properties of the models

- **Layouts.** Every fragment shape of `mma.sync` for INT8, FP8, FP16, BF16 and INT4 is a bijection between register slots and matrix coordinates (`m16n8k32ABijection`, `m16n8k32ACoverage` and their siblings).
- **Bank swizzles.** Eight rows with a 32-byte or 64-byte stride hit 32 distinct banks under the XOR swizzles (`xor32ConflictFree`, `xor64ConflictFree`, `Arith.swizzle32NoReplay`, `Arith.swizzle64NoReplay`).
- **Shuffles.** For every lane, offset and power-of-two width, all four modes match the pseudocode of the PTX ISA (`Arith.shflMatchesIsa`, `Arith.shflPeriodic`).
- **Integer products.** No partial dot product of the 12 integer shapes overflows `Int32` (`Arith.mmaDotFitsInt32`). Adding it to the accumulator can wrap by design. The saturating form is exact whenever the sum fits (`Arith.satfiniteExact`).
- **Decoders.** All finite E4M3FN and E5M2 codes, and all FP16 subnormals, have their exact value in binary32. NaN and infinity codes are characterized (`Arith.e4m3ExactValue`, `Arith.e5m2ExactValue`, `Arith.fp16SubnormalAndSpecial`).
- **Hazards.** A landed copy stays hidden from other warps until a CTA barrier, whatever else runs in between (`Pipeline.cross_warp_race_detected`). Inside a warp, one `__syncwarp` mask must cover writer and reader (`Pipeline.intra_warp_race_detected`).
- **Checked execution.** `Pipeline.Cta.stepChecked` and `Pipeline.Cta.runChecked` return `none` where the simulator throws. They reject a second copy into an address in flight, an overwrite of another thread's landed copy without a barrier, and a wait count above seven (`Pipeline.duplicate_issue_rejected`, `Pipeline.unsynced_overwrite_rejected`, `Pipeline.wait_above_seven_rejected`). A thread may overwrite its own landed copy, and after a CTA barrier any thread may (`Pipeline.self_overwrite_accepted`, `Pipeline.cta_barrier_overwrite_accepted`). An accepted run ends in the same state as the unchecked one (`Pipeline.runChecked_eq_run`).
- **Double buffering.** In a two-stage pipeline with a barrier before and after each read, no reachable state raises an alarm on a read, for any number of threads and tiles (`Pipeline.reachable_no_hazard`). Every prefetch and wait also passes the write and count checks, so no pipeline step is ever rejected (`Pipeline.reachable_writes_checked`, `Pipeline.reachable_step_checked`).
- **No tiles.** With `tiles = 0`, the step `finishEmpty` takes all threads from `start` to `done`. Nothing is copied, landed or recorded (`Pipeline.reachable_zero_tiles`).
- **Incomplete warps.** The full mask is accepted exactly on full warps (`Pipeline.full_mask_needs_full_warp`).

These results hold for the stated models. The pipeline model names a copy by one address instead of a byte range. Floating-point accumulation, timing and hardware behavior are outside the models. The C++ tests connect them to the implementation, and no result here was measured on a GPU.

## Verification

Run from the collection root with the pinned Lean toolchain, Python 3.11 or later, Make and a C++17 compiler.

```bash
lake build PtxSim
bash scripts/verify_all.sh entries/ptx-sim-verification
make -C entries/ptx-sim-verification/verify test
make -C entries/ptx-sim-verification/verify clean
```

The [test guide](verify/README.md) describes the eight groups of the C++ suite. It needs no GPU, CUDA toolkit or network access.

## Open Directions

- Record shared-memory reads in the detector, then prove that a missing barrier is reported under every order of the two warps.
- Replace the single address of a copy by a byte range and prove the overlap test of `check_smem_read` and `check_smem_write` for all access widths.
- Track happens-before across chained `__syncwarp` masks, so that the false alarm in `Pipeline.partial_masks_are_conservative` disappears without losing a real hazard.
- Extend the pipeline induction from two stages to any number of stages and wait distances.
- Model `std::fma` accumulation over binary32 and bound its difference from other summation orders.

## Citation

```bibtex
@misc{ioannidis2026ptxsimverification,
  author       = {Ioannidis, Nikolaos},
  title        = {Shuffles, Async Copies and Tensor Core Layouts of the {PTX} Simulator ptx-sim},
  year         = {2026},
  howpublished = {\url{https://github.com/aimbit-ni/math/tree/main/entries/ptx-sim-verification}}
}
```
