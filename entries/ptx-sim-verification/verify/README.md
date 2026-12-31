<!-- SPDX-License-Identifier: MIT -->
# Tests on the ptx-sim v0.2.0 header

The suite runs the scenarios of the [witness report](../FINDINGS_AND_WITNESSES.md) on a copy of the `v0.2.0` headers, commit `24b8292ab32a74de2e4517e6be94e3104e5cc672`. The [headers](include/ptx_sim/) are unmodified and carry their [MIT license](include/ptx_sim/LICENSE). No GPU, CUDA toolkit or network access is needed. Run from this directory.

```bash
make clean
make test
make clean
```

`make test` builds `verify_ptx_sim_audit`, runs all seven groups and exits non-zero on the first failed check. Checks stay active when `NDEBUG` is defined. To use another compiler, run `make CXX=clang++ test` after cleaning.

| Group | Coverage |
|---|---|
| `shuffles` | All four modes against the ISA pseudocode, for every lane, all six widths and operands 0 to 100, plus two operands above 2^31. The source formula of `v0.1.0` at the witnesses |
| `incomplete_warps` | CTAs of 1 to 64 threads under all three schedules. `activemask()` names the live lanes, and a full mask is rejected on every incomplete warp |
| `async_copies` | Missing CTA and warp barriers for all pairs of writing and reading warp, copies in flight after `wait_group(1)`, overwritten tiles and overlapping copies, under all three schedules. This includes the reader-first cases that `v0.2.0` does not report |
| `bank_counters` | Conflicts and replays of row strides 32, 64 and 128, both XOR swizzles and the wide loads |
| `pointer_guard` | Every base and pointer in a small window for all access widths, null pointers and invalid widths |
| `tensor_core` | All 12 integer shapes, wrapping and saturating, on mixed and extreme inputs, and all 6 floating shapes, against products computed from matrix coordinates |
| `decoders_and_words` | All 65,536 FP16 and BF16 codes and all 256 E4M3FN and E5M2 codes, bit for bit against the formula in `ArithVerify.lean`. All byte pairs of `dp4a`, all 256 `lop3` tables and funnel shifts from 0 to 100 |

The floating reference uses the same sequential `std::fma` order as the simulator. It checks the operand layout and the decoders, not the rounding of a GPU.
