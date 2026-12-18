module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row62
import ConductorDescent.NineMotion.Middle.Row63
import ConductorDescent.NineMotion.Middle.Row64
import ConductorDescent.NineMotion.Middle.Row65
import ConductorDescent.NineMotion.Middle.Row66
import ConductorDescent.NineMotion.Middle.Row67
import ConductorDescent.NineMotion.Middle.Row68
import ConductorDescent.NineMotion.Middle.Row69
import ConductorDescent.NineMotion.Middle.Row70
import ConductorDescent.NineMotion.Middle.Row71
import ConductorDescent.NineMotion.Middle.Row72
import ConductorDescent.NineMotion.Middle.Row73
import ConductorDescent.NineMotion.Middle.Row74
import ConductorDescent.NineMotion.Middle.Row75
import ConductorDescent.NineMotion.Middle.Row76

/-!
# Testing the 183 profiles from masks 62 through 76
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty62 : Absent 62 77 := by
  have e62 := single_row row62
  have e63 := e62.join (single_row row63)
  have e64 := e63.join (single_row row64)
  have e65 := e64.join (single_row row65)
  have e66 := e65.join (single_row row66)
  have e67 := e66.join (single_row row67)
  have e68 := e67.join (single_row row68)
  have e69 := e68.join (single_row row69)
  have e70 := e69.join (single_row row70)
  have e71 := e70.join (single_row row71)
  have e72 := e71.join (single_row row72)
  have e73 := e72.join (single_row row73)
  have e74 := e73.join (single_row row74)
  have e75 := e74.join (single_row row75)
  have e76 := e75.join (single_row row76)
  refine e76.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
