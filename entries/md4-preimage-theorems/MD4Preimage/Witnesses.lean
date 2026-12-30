-- SPDX-License-Identifier: MIT
import MD4Preimage.PaddedRFC1320

/-!
# `MD4Preimage.Witnesses`

End-to-end kernel verification of all six concrete `T^(0)` preimage witnesses and `N ± 1` negative controls.
-/

namespace MD4Preimage

/-! ## 7. Kernel-Verified Concrete Preimage Witnesses for Benchmark Target `T^(0)` -/

/-- Benchmark target `T^(0) = d69c6752db9556be98aa62101f8afa37` (little-endian words). -/
def T0_bench : State :=
  ⟨0x52679cd6#32, 0xbe5695db#32, 0x1062aa98#32, 0x37fa8a1f#32⟩

/-- End-to-end kernel check of all six `T^(0)` headline witnesses from Section 7.1 & Table 4,
together with `N - 1` and `N + 1` negative controls. -/
theorem section7_T0_all_six_witnesses_verified :
    let (_, M39, _, _) := buildN39 false IV_std T0_bench
      ⟨0x89025cc1#32, 0xb4734ca0#32, 0xdf2657c7#32 &&& F_free (buildN39 false IV_std T0_bench ⟨0x89025cc1#32, 0xb4734ca0#32, 0#32, 0#32⟩).1,
       0x89fdfa47#32 &&& F_br (buildN39 false IV_std T0_bench ⟨0x89025cc1#32, 0xb4734ca0#32, 0#32, 0#32⟩).1⟩
    let (M44_noFF, _, _) := buildM_N 44 false IV_std T0_bench ⟨0x15c98649#32, 0x9338d75f#32⟩
    let (M44_DM, _, _)   := buildM_N 44 true  IV_std T0_bench ⟨0x53f26dbc#32, 0xf97705aa#32⟩
    let (M45_noFF, _, _) := buildM_45 false IV_std T0_bench ⟨0xb18f1598#32, 0x22b36996#32, 0x6b935b79#32⟩
    let (msg40_55, _, _, _) := buildPad40 T0_bench ⟨0xdeffdfff#32, 0x4e2fdc79#32⟩
    let (M45_b1, _, _) := buildM_45 true IV_std ⟨0x9f5abf20#32, 0xdf889625#32, 0x84c88503#32, 0x84c88503#32⟩
      ⟨0x4fc68f51#32, 0x0beb85b8#32, 0xa61f7c1d#32⟩
    let (M45_b2, _, _) := buildPad45Block2 T0_bench ⟨0x9f5abf20#32, 0x84c88503#32, 0xf27f5dbe#32, 0x35ab675d#32⟩
    let msg45_119 := blockToBytes64 M45_b1 ++ blockToBytes55 M45_b2
    md4Compress 39 false IV_std M39 = T0_bench ∧
    md4Compress 38 false IV_std M39 ≠ T0_bench ∧
    md4Compress 40 false IV_std M39 ≠ T0_bench ∧
    md4Compress 44 false IV_std M44_noFF = T0_bench ∧
    md4Compress 43 false IV_std M44_noFF ≠ T0_bench ∧
    md4Compress 45 false IV_std M44_noFF ≠ T0_bench ∧
    md4Compress 44 true  IV_std M44_DM = T0_bench ∧
    md4Compress 45 false IV_std M45_noFF = T0_bench ∧
    md4Compress 44 false IV_std M45_noFF ≠ T0_bench ∧
    md4Compress 46 false IV_std M45_noFF ≠ T0_bench ∧
    msg40_55.length = 55 ∧ md4Padded 40 msg40_55 = T0_bench ∧
    md4Padded 39 msg40_55 ≠ T0_bench ∧ md4Padded 41 msg40_55 ≠ T0_bench ∧
    msg45_119.length = 119 ∧ md4Padded 45 msg45_119 = T0_bench ∧
    md4Padded 44 msg45_119 ≠ T0_bench ∧ md4Padded 46 msg45_119 ≠ T0_bench := by decide +kernel

end MD4Preimage
