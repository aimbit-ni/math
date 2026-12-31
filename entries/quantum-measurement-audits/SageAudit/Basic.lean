-- SPDX-License-Identifier: MIT
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace SageAudit

/-- Epistemic status tags used in Ivan Sage's Zenodo preprints (§1.3 of 20749928). -/
inductive PaperStatus where
  | theoremTag        -- [Т] claimed proven theorem
  | conditionalTag    -- [УТ] conditional theorem
  | hypothesisTag     -- [Г] physical/ontological hypothesis
  | predictionTag     -- [П] parameterized falsifiable prediction
  deriving DecidableEq, Repr

end SageAudit
