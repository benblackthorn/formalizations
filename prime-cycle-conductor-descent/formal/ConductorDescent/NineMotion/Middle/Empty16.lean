module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row16
import ConductorDescent.NineMotion.Middle.Row17

/-!
# Testing the 166 profiles from masks 16 through 17
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty16 : Absent 16 18 := by
  have e16 := single_row row16
  have e17 := e16.join (single_row row17)
  refine e17.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
