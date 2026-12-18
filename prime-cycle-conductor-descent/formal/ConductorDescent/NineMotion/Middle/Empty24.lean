module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row24
import ConductorDescent.NineMotion.Middle.Row25
import ConductorDescent.NineMotion.Middle.Row26

/-!
# Testing the 189 profiles from masks 24 through 26
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty24 : Absent 24 27 := by
  have e24 := single_row row24
  have e25 := e24.join (single_row row25)
  have e26 := e25.join (single_row row26)
  refine e26.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
