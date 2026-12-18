module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row12
import ConductorDescent.NineMotion.Middle.Row13

/-!
# Testing the 146 profiles from masks 12 through 13
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty12 : Absent 12 14 := by
  have e12 := single_row row12
  have e13 := e12.join (single_row row13)
  refine e13.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
