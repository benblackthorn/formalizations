module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row10
import ConductorDescent.NineMotion.Middle.Row11

/-!
# Testing the 114 profiles from masks 10 through 11
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty10 : Absent 10 12 := by
  have e10 := single_row row10
  have e11 := e10.join (single_row row11)
  refine e11.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
