module

public import Order25TableABCDefectStatement
import Order25SpectrumSolution

/-! Verify the real and rational defect columns for the six representatives. -/

public section

namespace LegendrePairs.Order25.FifthCensus.Spectra.TableABC

open GapData (defect)
open SixTables (member)
open LegendrePairs.Order25.FifthCensus.Spectra (answer rationalAt)

theorem printed_real_defects_native : ∀ n : Fin 6, defect ℝ (member n) = 96 :=
  fun n => (answer.2.2.1 n).2.1

theorem printed_rational_defects_native :
    ∀ n : Fin 6, defect ℚ (member n) = rationalAt n :=
  fun n => (answer.2.2.1 n).2.2

theorem printedRealDefects : printedRealDefectClaim := printed_real_defects_native

theorem printedRationalDefects : printedRationalDefectClaim := printed_rational_defects_native

end LegendrePairs.Order25.FifthCensus.Spectra.TableABC
