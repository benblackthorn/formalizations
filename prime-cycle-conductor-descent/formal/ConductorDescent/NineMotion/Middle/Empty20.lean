module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row20
import ConductorDescent.NineMotion.Middle.Row21

/-!
# Testing the 158 profiles from masks 20 through 21
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty20 : Absent 20 22 := by
  have e20 := single_row row20
  have e21 := e20.join (single_row row21)
  refine e21.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
