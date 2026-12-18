module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row14
import ConductorDescent.NineMotion.Middle.Row15

/-!
# Testing the 159 profiles from masks 14 through 15
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty14 : Absent 14 16 := by
  have e14 := single_row row14
  have e15 := e14.join (single_row row15)
  refine e15.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
