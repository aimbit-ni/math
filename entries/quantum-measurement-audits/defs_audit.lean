-- SPDX-License-Identifier: MIT
import Mathlib.Data.Real.Basic

/-- Admissible visibility parameter `V ∈ [0, 1]`
of an anisotropic dephasing channel (§7.1 / §9.5 of 20749928). -/
def AdmissibleVisibility (s : Set ℝ) : Prop :=
  ∀ v ∈ s, 0 ≤ v ∧ v ≤ 1
