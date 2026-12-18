module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row22
import ConductorDescent.NineMotion.Middle.Row23

/-!
# Testing the 109 profiles from masks 22 through 23
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty22 : Absent 22 24 := by
  have e22 := single_row row22
  have e23 := e22.join (single_row row23)
  refine e23.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
