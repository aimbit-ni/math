-- SPDX-License-Identifier: MIT
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MfAudit

/-- Layout parameters `(w, H, R, m0, Kmax, h)` of a MultiFloat Profile-U format (Table 1 of Zenodo 25727245). -/
structure MfParams where
  w : Nat
  H : Nat
  R : Nat
  m0 : Nat
  kmax : Nat
  h : Nat
  deriving DecidableEq, Repr

def mf4Params : MfParams := ⟨4, 4, 2, 6, 8, 1⟩
def mf6Params : MfParams := ⟨6, 8, 4, 20, 42, 3⟩
def mf8Params : MfParams := ⟨8, 16, 8, 72, 182, 5⟩
def mf16Params : MfParams := ⟨16, 32, 1024, 17408, 48126, 13⟩

/-- Closed-form Profile-U lattice integer decode `K(m) = m + max(0, m - m0)` (Eq. 2 of Zenodo 25727245).
The subtraction is truncated on `ℕ` and realizes the `max`: for `m0 ≤ m` the value is `2 * m - m0`, and below the knee (`m < m0`)
`m - m0` is `0`, so `decodeU m0 m = m`. Both cases agree at `m = m0`. -/
def decodeU (m0 m : Nat) : Nat :=
  m + (m - m0)

end MfAudit
