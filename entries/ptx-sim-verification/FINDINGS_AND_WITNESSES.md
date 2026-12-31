# Findings and witnesses for ptx-sim

**Revisions.** `aimbit-ni/ptx-sim` [`v0.1.0` at `9d59ac9`](https://github.com/aimbit-ni/ptx-sim/tree/9d59ac9b7f13a145fd0a51fa9265739cce2a94a5), [`v0.2.0` at `24b8292ab32a74de2e4517e6be94e3104e5cc672`](https://github.com/aimbit-ni/ptx-sim/tree/24b8292ab32a74de2e4517e6be94e3104e5cc672) and [`v0.2.1` at `e8f4ba5911362c28804f83b75e154d046b041c19`](https://github.com/aimbit-ni/ptx-sim/tree/e8f4ba5911362c28804f83b75e154d046b041c19). Links point to `include/ptx_sim/ptx_sim.hpp` at these commits. The [Lean library](PtxSim.lean) and the [C++17 suite](verify/) are MIT-licensed, as is the simulator. All three have the same author.

**Reading the evidence.** Theorems without a prefix are in `PtxSim.Formal.Counterexamples`. The prefixes `Arith.` and `Pipeline.` stand for `PtxSim.Formal.Arith.` and `PtxSim.Formal.Pipeline.`. Lean checks models of the source, not the C++ itself. During the audit, native programs reproduced the first five defects on the unmodified `v0.1.0` header. The bundled suite contains only the `v0.2.1` header and checks the repaired behavior. Between `v0.2.0` and `v0.2.1`, the headers differ only in the version number and the wait count of section 6.

## 1. Shuffle operands above 31

PTX reads only the low five bits `b[4:0]` of the `shfl.sync` operand. [`v0.1.0` lines 589-607](https://github.com/aimbit-ni/ptx-sim/blob/9d59ac9b7f13a145fd0a51fa9265739cce2a94a5/include/ptx_sim/ptx_sim.hpp#L589-L607) compared the full 32-bit operand with the sub-warp bounds, so 33 counted as out of range and the lane received its own value. [`v0.2.0` line 691](https://github.com/aimbit-ni/ptx-sim/blob/24b8292ab32a74de2e4517e6be94e3104e5cc672/include/ptx_sim/ptx_sim.hpp#L691) masks it first.

| Mode, width 32 | Lane | Operand | Source in `v0.1.0` | Source in PTX and `v0.2.0` | Theorem |
|---|---:|---:|---:|---:|---|
| butterfly | 1 | 33 | 1 | 0 | `v010_shfl_bfly_arg33_diverges` |
| up | 1 | 33 | 1 | 0 | `v010_shfl_up_arg33_diverges` |
| down | 0 | 33 | 0 | 1 | `v010_shfl_down_arg33_diverges` |

Operands below 32 were never affected, nor was the index mode (`v010_shfl_agrees_below_32`). `Arith.shflMatchesIsa` proves that the repaired source lane equals the ISA pseudocode for every lane, offset and power-of-two width.

One surprise belongs to PTX and is no defect. A butterfly with an offset of at least the width can leave its sub-warp. At width 16 and offset 16, lane 16 reads lane 0 (`ptx_shfl_bfly_crosses_subwarp_at_arg16`).

## 2. Masks that name missing lanes

A CTA of 37 threads ends in a warp with five lanes, so its active mask is `0x1f`. [`v0.1.0` lines 478-482](https://github.com/aimbit-ni/ptx-sim/blob/9d59ac9b7f13a145fd0a51fa9265739cce2a94a5/include/ptx_sim/ptx_sim.hpp#L478-L482) replaced `mask` by `mask & active`. The mask `0xffffffff` therefore passed on every live lane although it names 27 lanes that do not exist (`v010_tail_warp_accepts_27_missing_lanes`).

[`v0.2.0` lines 560-566](https://github.com/aimbit-ni/ptx-sim/blob/24b8292ab32a74de2e4517e6be94e3104e5cc672/include/ptx_sim/ptx_sim.hpp#L560-L566) rejects such a mask and accepts `0x1f` (`v020_tail_warp_rejects_full_mask`). The new `activemask()` returns the lanes that exist. In general, an accepted mask names live lanes only (`Pipeline.accepted_lanes_are_live`), and the full mask is accepted exactly on full warps (`Pipeline.full_mask_needs_full_warp`).

This follows the strict reading of the `sm_70+` rules, under which every lane in the mask has to take part. The audit did not test how a device treats lanes that were never launched.

## 3. Missing barriers and waits around `cp.async`

[`v0.1.0` lines 179-189](https://github.com/aimbit-ni/ptx-sim/blob/9d59ac9b7f13a145fd0a51fa9265739cce2a94a5/include/ptx_sim/ptx_sim.hpp#L179-L189) copied the bytes when a group was waited for and kept no record of the writer. Loads were not checked. `v0.2.0` records each landed copy ([`v0.2.0` lines 181-189](https://github.com/aimbit-ni/ptx-sim/blob/24b8292ab32a74de2e4517e6be94e3104e5cc672/include/ptx_sim/ptx_sim.hpp#L181-L189)), checks every issue and load ([`v0.2.0` lines 311-339](https://github.com/aimbit-ni/ptx-sim/blob/24b8292ab32a74de2e4517e6be94e3104e5cc672/include/ptx_sim/ptx_sim.hpp#L311-L339)) and publishes records in `__syncthreads` and `__syncwarp` ([`v0.2.0` lines 650-668](https://github.com/aimbit-ni/ptx-sim/blob/24b8292ab32a74de2e4517e6be94e3104e5cc672/include/ptx_sim/ptx_sim.hpp#L650-L668)).

The model runs two warps through one explicit interleaving. Lanes 0 to 7 of warp 0 copy one row each, and a warp loads all eight rows.

| Trace | `v0.1.0` | `v0.2.0` | Theorem |
|---|---|---|---|
| Warp 0 lands its copies, then warp 1 loads without a barrier | New data, no error | Error | `v010_fifo_hides_missing_barrier`, `v020_fifo_flags_missing_barrier` |
| Warp 1 loads first, then warp 0 copies | Old data, no error | **Old data, no error** | `v010_reverse_exposes_stale_rows`, `v020_reader_first_is_not_flagged` |
| Warp 0 loads its own rows without `__syncwarp` | No error | Error | `intra_warp_load_needs_syncwarp` |
| One group is committed, `wait_group(1)` and a CTA barrier follow, then a load | Old data, no error | Error | `wait_group_one_leaves_only_group_in_flight` |
| Warp 0 reads a tile and stages the next one into the same rows before warp 1 has read | Warp 1 gets the wrong tile, no error | Error | `missing_consumed_barrier_overwrites_tile` |

With the missing barrier or wait in place, the repaired traces load the expected rows without an error. Lean proves this for the first, third and last trace.

**What the first row means.** The default schedule starts lanes in ascending order. That order happens to land the copies of warp 0 before warp 1 loads, so the bug was invisible in `v0.1.0`. `v0.2.0` reports it although the loaded data is correct.

**Limit of the repair.** The detector knows writes but not reads. When the reader runs before the copy is issued, there is nothing to report yet, and the later copy does not look back. The C++ suite pins this down for both directions:

| Schedule | Warp 0 writes, warp 1 reads | Warp 1 writes, warp 0 reads |
|---|---|---|
| `fifo` | Error | Old data, no error |
| `reverse` | Old data, no error | Error |
| `round_robin_warps` | Error | Error |

The last trace of the first table has the same limit. If every warp finishes its load before the overwrite is issued, nothing is reported. A clean run under one schedule therefore does not prove that all barriers are present. [`v0.2.0` lines 290-302](https://github.com/aimbit-ni/ptx-sim/blob/24b8292ab32a74de2e4517e6be94e3104e5cc672/include/ptx_sim/ptx_sim.hpp#L290-L302) provides the three schedules.

**General results.** Once a copy has landed, any number of operations without a CTA barrier keeps it hidden from other warps (`Pipeline.cross_warp_race_detected`). A copy in flight is reported to every reader, even right after a barrier (`Pipeline.inflight_read_detected`). After a barrier, landed copies never raise an alarm (`Pipeline.cta_barrier_no_false_positive`). Chained partial masks can raise a false alarm (`Pipeline.partial_masks_are_conservative`).

## 4. Pointers of shared-memory probes

[`v0.1.0` lines 784-792](https://github.com/aimbit-ni/ptx-sim/blob/9d59ac9b7f13a145fd0a51fa9265739cce2a94a5/include/ptx_sim/ptx_sim.hpp#L784-L792) checked only the access width and stored `ptr - base` as an unsigned 64-bit number.

- With the base at 32 and the pointer at 16, the offset wrapped to 2^64 - 16 (`v010_pointer_below_base_wraps`).
- A 4-byte access two bytes past the base was accepted. It touches words 0 and 1, so one access was charged to two banks (`v010_accepts_misaligned_word`).

[`v0.2.0` lines 889-896](https://github.com/aimbit-ni/ptx-sim/blob/24b8292ab32a74de2e4517e6be94e3104e5cc672/include/ptx_sim/ptx_sim.hpp#L889-L896) rejects both, along with null pointers. For every accepted pointer below 2^64, the offset equals the true difference (`v020_pointer_guard`).

## 5. Bank conflicts and replays

[`v0.1.0` lines 731-752](https://github.com/aimbit-ni/ptx-sim/blob/9d59ac9b7f13a145fd0a51fa9265739cce2a94a5/include/ptx_sim/ptx_sim.hpp#L731-L752) summed the extra words over all banks. This total is correct, but it does not say how many passes the load needs, because all banks work in parallel.

An unswizzled `ldmatrix.x1` with a 32-byte row stride shows the difference. Sixteen banks are hit twice and sixteen stay idle. That gives 16 conflicts but only one replay (`unswizzled_x1_conflicts_exceed_replays`). [`v0.2.0` lines 833-855](https://github.com/aimbit-ni/ptx-sim/blob/24b8292ab32a74de2e4517e6be94e3104e5cc672/include/ptx_sim/ptx_sim.hpp#L833-L855) counts both. `Arith.plainOneReplay` proves the same numbers for a model of the actual loop, and `Arith.swizzle32NoReplay` proves that the XOR swizzle brings both to zero.

`v0.1.0` had no counter for replays. This was a gap in the metric and not a wrong count. Neither counter is calibrated against hardware.

## 6. Wait counts above seven

The host simulator only rejected negative counts, in [`v0.1.0` lines 714-722](https://github.com/aimbit-ni/ptx-sim/blob/9d59ac9b7f13a145fd0a51fa9265739cce2a94a5/include/ptx_sim/ptx_sim.hpp#L714-L722) and still in [`v0.2.0` lines 815-824](https://github.com/aimbit-ni/ptx-sim/blob/24b8292ab32a74de2e4517e6be94e3104e5cc672/include/ptx_sim/ptx_sim.hpp#L815-L824). The device bridge of `v0.2.0` accepts 0 to 7: its template has a `static_assert`, and its run-time version traps on any other count ([`cuda_bridge.cuh` lines 131-156](https://github.com/aimbit-ni/ptx-sim/blob/24b8292ab32a74de2e4517e6be94e3104e5cc672/include/ptx_sim/cuda_bridge.cuh#L131-L156)). A kernel could pass on the host and fail on the device.

| Count | Host in `v0.2.0` | Device bridge | Host in `v0.2.1` |
|---:|---|---|---|
| -1 | Error | Rejected | Error |
| 0 to 7 | Accepted | Accepted | Accepted |
| 8 and above | **Accepted** | Rejected | Error |

The witness is the count 8 (`v020_accepts_wait_group_8`), and the defect consists of exactly the counts above seven (`v020_wait_group_defect_iff`). [`v0.2.1` lines 815-824](https://github.com/aimbit-ni/ptx-sim/blob/e8f4ba5911362c28804f83b75e154d046b041c19/include/ptx_sim/ptx_sim.hpp#L815-L824) checks both ends, so host and device agree on every integer (`v021_wait_group_matches_ptx`).

The name `ptxValidWaitGroup` in the Lean file stands for the range of the device bridge. The published [PTX ISA](https://docs.nvidia.com/cuda/parallel-thread-execution/) describes the operand as an integer constant and states no upper bound.

## 7. Model gaps closed for v0.2.1

A review of this library found three places where the models covered less than the simulator does. The simulator itself was correct in all three.

**Checks on writes.** `Pipeline.Cta.step` accepts every operation, while the simulator throws in [`check_smem_write`, lines 311-320](https://github.com/aimbit-ni/ptx-sim/blob/e8f4ba5911362c28804f83b75e154d046b041c19/include/ptx_sim/ptx_sim.hpp#L311-L320). `Pipeline.Cta.stepChecked` and `Pipeline.Cta.runChecked` now return `none` in these cases.

| Trace on one address | Simulator | Theorem |
|---|---|---|
| Two copies without a wait, from any two threads | `overlapping in-flight cp.async` | `Pipeline.duplicate_issue_rejected` |
| Thread 0 lands its copy, then thread 1 copies | `unsynchronized cp.async overwrite` | `Pipeline.unsynced_overwrite_rejected` |
| Thread 0 lands its copy, then copies again | Accepted | `Pipeline.self_overwrite_accepted` |
| Thread 0 lands its copy, a CTA barrier follows, then thread 1 copies | Accepted | `Pipeline.cta_barrier_overwrite_accepted` |

In every reachable state of the double-buffered pipeline, all enabled prefetches and waits pass these checks (`Pipeline.reachable_writes_checked`). Every reachable state is therefore the result of a run without an exception (`Pipeline.reachable_run_checked`).

**Pipelines without tiles.** The earlier model prefetched tile 0 even when there was none. `prefetchFirst` now requires `0 < tiles`, and the new step `finishEmpty` ends an empty pipeline. No copy is ever issued, landed or recorded (`Pipeline.reachable_zero_tiles`).

**INT8 fragments of `m16n8k16`.** The earlier theorems described only the 16-bit packing, with 4 registers of 2 elements for A and 2 registers of 2 elements for B. INT8 packs 2 registers of 4 bytes for A and 1 register of 4 bytes for B ([lines 1008-1011](https://github.com/aimbit-ni/ptx-sim/blob/e8f4ba5911362c28804f83b75e154d046b041c19/include/ptx_sim/ptx_sim.hpp#L1008-L1011)). `PtxSim.Formal.m16n8k16Int8ABijection`, `PtxSim.Formal.m16n8k16Int8ACoverage` and their B counterparts prove that this packing is a bijection too.

## Theorem count

The library has 807 theorems: 23 on layouts, 406 on arithmetic, 357 on the pipeline and 21 witnesses. All are public. An automated audit classifies 229 as headline and 578 as helper. The manifest also checks the seven generated field projections of `Pipeline.Inv`, 814 constants in all. The kernel reports only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction and limits

Run the [verification commands](README.md#verification) from the collection root. The [test guide](verify/README.md) lists the eight groups. The models leave out byte-range overlap of copies, floating-point accumulation, timing and divergent control flow. No result was measured on a GPU.
