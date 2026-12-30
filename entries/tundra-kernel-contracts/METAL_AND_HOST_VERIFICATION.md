# Metal and host verification of Tundra v0.2.2

On 30 December 2026, the same four parity programs passed **48 of 48 cases** on a physical **Apple M1 Max with 32 GPU cores** on each of two builds. The baseline was [Tundra at `bfecf60`](https://github.com/alesha-pro/Tundra/tree/bfecf603edcbefa83618704af5c276eb295f75c6). The second build included the routed LoRA, additive GGUF, Q64 RoPE and pre-head KL changes, with Git tree `892bb55a1d930b7c36d551241332eac37a329f38`. All printed parity metrics matched across builds.

The tests used Metal 4 on arm64 macOS 27.2 (26B123), Apple Clang 21.0.0 and CMake 4.2.1. The Release build used the default Flash-Next geometry, C++20 and runtime compilation of the Metal shaders. The programs exercised synthetic inputs without model weights.

## GPU parity

| Program | Cases per build | What the comparison established |
|---|---:|---|
| `gdn_parity` | 11/11 | Four window lengths and seven state-retention cases. History was exact and verify preserved state. Verify and commit outputs agreed bitwise, as did the prefix and partial-commit comparisons. |
| `gdn_prompt_parity` | 28/28 | Maximum relative errors of `2.99e-7` for output, `2.08e-4` for FP16 output and `2.34e-7` for state. All histories matched exactly. |
| `qsa_parity` | 4/4 | All 6,153 selected IDs matched at context 3,000. Relative L2 error for attention with gating was `2.53e-7`. |
| `qsa_prompt_parity` | 5/5 | Across 96 rows, maximum attention relative L2 error was `4.22e-4`. Worst score error divided by one plus the absolute reference was `2.84e-6`. |
| **Total** | **48/48** | Both builds also passed all four Metal CTest entries. |

Each program used its original tolerances and exact comparisons. Separate FP32 diagnostics measured a maximum distance of 14,942 ULP for GDN decode output over windows of one to four tokens, even though relative L2 error stayed at or below `1.76e-7`. Near zero a small absolute error can span many FP32 codes. Passing parity therefore does not imply bitwise equality of all floating-point outputs.

## Latency

GDN decode timings are medians of seven samples after warm-up. Each sample rotated 72 dispatches across 36 layer states. Bandwidth counts state traffic only, with 6.3 MB for commit and 3.1 MB for verify.

| Tokens | Mode | Base µs/layer | Patched µs/layer | Base GB/s | Patched GB/s |
|---:|---|---:|---:|---:|---:|
| 1 | commit | 35.65 | 38.99 | 176.5 | 161.4 |
| 1 | verify | 20.35 | 23.62 | 154.6 | 133.2 |
| 2 | commit | 41.79 | 41.80 | 150.5 | 150.5 |
| 2 | verify | 26.82 | 26.09 | 117.3 | 120.6 |
| 3 | commit | 47.70 | 47.38 | 131.9 | 132.8 |
| 3 | verify | 31.85 | 32.05 | 98.8 | 98.2 |
| 4 | commit | 53.54 | 53.10 | 117.5 | 118.5 |
| 4 | verify | 37.63 | 38.23 | 83.6 | 82.3 |

The QSA window measures five dependent dispatches together. Prompt timings cover a chunk of 2,048 rows.

| Workload | Unit | Base | Patched |
|---|---|---:|---:|
| QSA decode, one token | µs/window | 268.04 | 210.96 |
| QSA decode, three tokens | µs/window | 261.13 | 159.37 |
| QSA prompt attention, start 0 | ms/chunk | 36.38 | 33.13 |
| QSA prompt attention, start 30,000 | ms/chunk | 67.54 | 67.03 |
| QSA prompt flash without merge, start 30,000 | ms/chunk | 80.29 | 80.34 |
| GDN sequential decode over prompt | ms/chunk | 13.43 | 13.49 |
| GDN `scanr_4`, two runs | ms/chunk | 8.388, 8.423 | 8.518, 8.379 |
| GDN chunked, two runs | ms/chunk | 18.069, 16.204 | 16.347, 16.265 |

The patches leave the measured Metal shaders unchanged. These paired observations record run-to-run variation under changing load and clock frequency. They do not establish a speedup.

## Host regression tests

| Modular executable | Base checks passed | Patched checks passed |
|---|---:|---:|
| `core_cli_test` | 842 | 842 |
| `additive_cvec_test` | 541 | 541 |
| `lora_gguf_test` | 3,358 | 3,373 |
| `plugin_registry_test` | 702 | 751 |
| **Total** | **5,443** | **5,507** |

The patched modular build passed with strict warnings enabled. The LoRA regressions checked end indices 2,147,483,648 and 2,147,558,400 and the launch rounding boundary without allocating tensors of those sizes. A separate 1,999-check harness compared the actual GGUF manifest and loader on ten files. Disagreements fell from four to zero. The [bundled simulator](sim/) retains the baseline fixtures to reproduce the differences.

The TF32, RMSNorm, Q64 and KL host tests also passed with nonrecovering UBSan. The TF32 test covered both signs of every low NaN payload from 1 through 8,191, plus infinities. A 113-bit reference checked all 96 Q64 step words to within half a tick. The largest sine or cosine discrepancy was one FP32 ULP at the sampled positions through 10,000,000. The [positional benchmark](bench_positional/results.txt) gives the underlying comparison by geometry and position.

For the pre-head certificate, 2,000 synthetic linear heads of size 97 by 13 gave a maximum absolute KL difference of `9.66338121e-13` nats against an independent log-softmax calculation. A certificate requires matched prefixes, masks, weights and positive temperature, plus a justified allowance for quantization and matrix-vector evaluation. A nonlinear soft cap or a change in sampling support requires a separate argument.

## Scope of the hardware evidence

The Metal tests cover GDN and QSA. The CUDA changes received host numerical checks and limited Clang syntax checking. No NVIDIA device or nvcc was used. GPU RoPE accuracy, CUDA latency, generated instructions and end-to-end language-model KL remain unmeasured.
