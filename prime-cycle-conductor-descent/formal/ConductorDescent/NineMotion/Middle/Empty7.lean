module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row7
import ConductorDescent.NineMotion.Middle.Row8
import ConductorDescent.NineMotion.Middle.Row9

/-!
# Testing the 148 profiles from masks 7 through 9
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty7 : Absent 7 10 := by
  have e7 := single_row row7
  have e8 := e7.join (single_row row8)
  have e9 := e8.join (single_row row9)
  refine e9.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
