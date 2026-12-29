module

public import BHP3LiteralSeed
public import BHC5CurveRows

import BHC5CurveRowsPhysical
import BHP3Numbered

public section

/- CurveRows defines both marked dimension expressions used in the comparison. -/
namespace BHP3CRT.MarkedReadback
open BHP3Rect
open Butson.SheetMeasure

theorem same_marks :
    let H := Numbered.printed Numbered.fifthRoot
    let S := Numbered.tensorSquare H
    CurveRows.defects H (false,0) = (0,0) ∧
    CurveRows.defects S ((false,0),(false,0)) = (419,259) := by
  let H := Numbered.printed Numbered.fifthRoot
  let S := Numbered.tensorSquare H
  exact ⟨(CurveRows.defects_eq H (false,0)).trans Numbered.isolated_square.1,
    (CurveRows.defects_eq S ((false,0),(false,0))).trans Numbered.isolated_square.2.1⟩

end BHP3CRT.MarkedReadback
