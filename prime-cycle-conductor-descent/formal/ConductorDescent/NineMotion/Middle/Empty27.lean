module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row27
import ConductorDescent.NineMotion.Middle.Row28
import ConductorDescent.NineMotion.Middle.Row29
import ConductorDescent.NineMotion.Middle.Row30

/-!
# Testing the 173 profiles from masks 27 through 30
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty27 : Absent 27 31 := by
  have e27 := single_row row27
  have e28 := e27.join (single_row row28)
  have e29 := e28.join (single_row row29)
  have e30 := e29.join (single_row row30)
  refine e30.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
