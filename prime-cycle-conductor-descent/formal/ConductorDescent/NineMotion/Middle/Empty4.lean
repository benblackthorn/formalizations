module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row4
import ConductorDescent.NineMotion.Middle.Row5
import ConductorDescent.NineMotion.Middle.Row6

/-!
# Testing the 155 profiles from masks 4 through 6
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty4 : Absent 4 7 := by
  have e4 := single_row row4
  have e5 := e4.join (single_row row5)
  have e6 := e5.join (single_row row6)
  refine e6.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
