module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row0
import ConductorDescent.NineMotion.Middle.Row1
import ConductorDescent.NineMotion.Middle.Row2
import ConductorDescent.NineMotion.Middle.Row3

/-!
# Testing the 172 profiles from masks 0 through 3
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty0 : Absent 0 4 := by
  have e0 := single_row row0
  have e1 := e0.join (single_row row1)
  have e2 := e1.join (single_row row2)
  have e3 := e2.join (single_row row3)
  refine e3.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
