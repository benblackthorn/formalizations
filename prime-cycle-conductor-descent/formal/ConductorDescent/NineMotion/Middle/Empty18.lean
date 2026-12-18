module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row18
import ConductorDescent.NineMotion.Middle.Row19

/-!
# Testing the 154 profiles from masks 18 through 19
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty18 : Absent 18 20 := by
  have e18 := single_row row18
  have e19 := e18.join (single_row row19)
  refine e19.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
