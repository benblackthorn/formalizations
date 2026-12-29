module

public import Order25TableABCDefectStatement
import Order25TableABCDefectSolution

/-! Evaluate both defect columns on the specified matrices. -/

public section

namespace LegendrePairs.Order25.FifthCensus.Spectra.TableABC

open LegendrePairs.Order25.FifthCensus.GapData (defect)
open LegendrePairs.Order25.FifthCensus.SixTables (member)

/-- The both-cubic row and the zero row are the original printed members. -/
theorem printedDefectColumns_instance :
    defect ℝ (member (5 : Fin 6)) = 96 ∧
    defect ℚ (member (0 : Fin 6)) = 96 ∧
    defect ℚ (member (5 : Fin 6)) = 20 :=
  ⟨printedRealDefects (5 : Fin 6),
    ⟨printedRationalDefects (0 : Fin 6), printedRationalDefects (5 : Fin 6)⟩⟩

/-- Test both defect columns on the two transpose-related single-cubic labels. -/
theorem printedDefectNativeColumns_instance :
    defect ℝ (member (3 : Fin 6)) = 96 ∧ defect ℝ (member (4 : Fin 6)) = 96 ∧
    defect ℚ (member (3 : Fin 6)) = 16 ∧
    defect ℚ (member (4 : Fin 6)) = 16 :=
  ⟨printed_real_defects_native (3 : Fin 6), printed_real_defects_native (4 : Fin 6),
    printed_rational_defects_native (3 : Fin 6),
    printed_rational_defects_native (4 : Fin 6)⟩

end LegendrePairs.Order25.FifthCensus.Spectra.TableABC
