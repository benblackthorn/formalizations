module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row77
import ConductorDescent.NineMotion.Middle.Row78
import ConductorDescent.NineMotion.Middle.Row79
import ConductorDescent.NineMotion.Middle.Row80
import ConductorDescent.NineMotion.Middle.Row81
import ConductorDescent.NineMotion.Middle.Row82
import ConductorDescent.NineMotion.Middle.Row83
import ConductorDescent.NineMotion.Middle.Row84
import ConductorDescent.NineMotion.Middle.Row85
import ConductorDescent.NineMotion.Middle.Row86
import ConductorDescent.NineMotion.Middle.Row87
import ConductorDescent.NineMotion.Middle.Row88
import ConductorDescent.NineMotion.Middle.Row89
import ConductorDescent.NineMotion.Middle.Row90
import ConductorDescent.NineMotion.Middle.Row91

/-!
# Testing the 184 profiles from masks 77 through 91
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty77 : Absent 77 92 := by
  have e77 := single_row row77
  have e78 := e77.join (single_row row78)
  have e79 := e78.join (single_row row79)
  have e80 := e79.join (single_row row80)
  have e81 := e80.join (single_row row81)
  have e82 := e81.join (single_row row82)
  have e83 := e82.join (single_row row83)
  have e84 := e83.join (single_row row84)
  have e85 := e84.join (single_row row85)
  have e86 := e85.join (single_row row86)
  have e87 := e86.join (single_row row87)
  have e88 := e87.join (single_row row88)
  have e89 := e88.join (single_row row89)
  have e90 := e89.join (single_row row90)
  have e91 := e90.join (single_row row91)
  refine e91.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
