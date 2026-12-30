# Tundra butterfly verification

Run these commands from the entry directory. Host tests use Clang with C++17, POSIX APIs and the UBSan runtime. Override the compiler with `make -C sim CXX=clang++ test` if needed.

| Command | Coverage |
| --- | --- |
| `(cd ../.. && lake build TundraAudit)` | Build the Lean library as described in the [verification guide](../README.md#verification) |
| `make -C sim test` | Three C++17 host executables, including UBSan contract tests and the CUDA runner's comparison loop on ptx-sim |
| `make -C sim cuda-syntax` | Clang CUDA host and sm_86 device parsing and type checking with local declarations |
| `make -C sim cuda-sm86` | Compile with nvcc and run on an RTX 3090 |
| `make -C sim cuda-sm80` | Compile with nvcc and run on an A100 |

The syntax check uses no SDK, assembler, linker or GPU. The declarations in `syntax/` are excluded from both hardware targets. The hardware targets require a matching CUDA toolkit, driver and device. They report the device, two ULP histograms, failures and the mean CUDA event time for 20 repetitions per sliced batch after warm-up. Input transfers and host comparisons are outside the timed interval. Timings include diagnostic ballots.

## What is compared

The result is the HC down kernel's sum of squares `ssg[row, tile]`. Each CTA covers 1,024 columns, so each 2,048-column row has two independently checked outputs. The bridge isolates the reduction before normalization, quantization and projection. It extends the fixed-size source to partial tiles and zero-fills individual missing float4 components. Both targets use the same kernel templates and eight-row dispatcher.

1. Round the first square to binary32. Accumulate y, z and w with explicit fused multiply-adds. Host builds disable implicit contraction. Hardware builds use `-O3 -std=c++17 --fmad=false --ftz=false` and explicit round-to-nearest intrinsics.
2. Keep all 32 lanes participating. Ballot the full warp, live column prefix and sole owner per live token. Pad to P = 1, 2, 4 or 8. At offsets 16, 8, 4, 2 and 1 perform packed exchanges followed by plain XOR steps. Only owners store into shared memory.
3. All 256 threads rendezvous. Sum the eight warp outputs serially from positive zero. The scalar oracle evaluates the same pairs low lane first, with no packed registers or simulator calls.

Inputs use Tundra's original SplitMix generator, seed and five distributions from `rmsnorm_batch_invariance_host_test.cpp`. The matrix covers every batch size 1–16 and columns 64, 127, 128, 256, 300, 516, 1024, 1025 and 2048. Each group reuses 16 independent solo results. Comparisons use raw 32-bit words. Nonfinite outputs fail, including an unwritten poisoned slot.

## Evidence and limits

The [Lean module](../TundraAudit/PtxButterflyBridge.lean) checks all 160 lane–offset pairs and all proper nonempty lane prefixes. It constructs symbolic trees tagged with source lane and token, normalizes operand order using commutativity, and checks all 36 live window/row pairs against the low-first tree. A separate lemma relates a normalized exchange to keep-plus-remote-send. The row proof accepts any deterministic four-input contraction, with a left-associated magma instance. It uses no associativity. The zero identity reconciles the initial zero of the serial loop. The CTA model projects all load, store and fold paths onto the same barrier sequence.

Lean checks this mathematical model. It does not certify the C++ translation, compiler, binary32 implementation or a GPU. The vendored ptx-sim scheduler runs lanes in deterministic FIFO order. It checks mask participation, shuffle sources and collective arrival for the executed cases. Bit comparisons test the prescribed IEEE-754 evaluation order on this host. A physical 0-ULP claim requires running the matching hardware target with the same compiler flags, contraction order, rounding and subnormal settings.

| Local result | Count |
| --- | ---: |
| Batch cases / rows | 720 / 6,120 |
| Exact batch–solo / batch–host tile comparisons | 7,480 / 7,480 |
| Simulated warps / CTA barriers | 17,600 / 2,200 |
| Warp shuffles / participating lane calls | 117,920 / 3,773,440 |
| Warp ballots / owner stores | 52,800 / 66,880 |
| Positive inactive reads / barrier mismatches | 0 / 0 |
| Expected inactive-source exceptions | 31 / 31 |
| Expected full-mask divergence / CTA divergence | 1 / 1 |
| CPU assertions | 1,999 |

The simulator counts include solo references. Negative controls and the runner self-test are separate. A partial member mask with a missing XOR source raises `inactive shuffle source`. Using the full mask inside a divergent branch leaves the rendezvous incomplete instead.

## CPU contracts

- Checked integer builtins reproduce the low 32 bits and report overflow without invoking undefined behavior. Both large products overflow. For 67,108,863 × 32 only the addition of 255 overflows. Widen before multiplication and keep bounds and grid-stride iteration in 64 bits.
- The scalar temperature-one radix and sampling port reproduces the invalid second sibling. For proposals sampled from the full draft law, apply nucleus filtering to the target only. The exact test uses proposal weights 5/8, 1/8, 2/8 and target 1/2, 1/2, 0. Enumerating both proposals and both acceptance coins yields 800, 800, 0 over 1,600 equally weighted cases. This result is specific to the stated proposal law and fixture.
- The actual ReasoningGate runs four dialects and 13 deadline budgets. The ATEM-specific Glimmer snapshot code matches serial and verify scales on 96 root-to-node paths from two 16-node trees and three ramps.
- Ten temporary GGUF v3 files exercise the real manifest and loader. The four disagreements are a BF16 alias, layer zero, a leading zero and a two-dimensional additive tensor. The proposed common additive rule agrees with the loader on all ten. Packed projection banks are outside this rule. All fixes are test-local.

## Source provenance

`include/ptx_sim/` contains the unmodified MIT headers and license. Tundra's MIT license accompanies the vendored gate, LoRA dependency and manifest sources in `include/tundra/`. Four C++20 string predicates in the manifest's LoRA code use C++17 equivalents. The control-vector code is unchanged. The tree function is a host port of `glimmer_runner.cu`. The reduction adapts `s26_tsum.cuh` and the invariant down path in `hc_q8_bigblk.cu`.
