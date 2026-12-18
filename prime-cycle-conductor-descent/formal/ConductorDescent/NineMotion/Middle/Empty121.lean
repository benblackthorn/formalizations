module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row121
import ConductorDescent.NineMotion.Middle.Row122
import ConductorDescent.NineMotion.Middle.Row123
import ConductorDescent.NineMotion.Middle.Row124
import ConductorDescent.NineMotion.Middle.Row125
import ConductorDescent.NineMotion.Middle.Row126
import ConductorDescent.NineMotion.Middle.Row127
import ConductorDescent.NineMotion.Middle.Row128
import ConductorDescent.NineMotion.Middle.Row129
import ConductorDescent.NineMotion.Middle.Row130
import ConductorDescent.NineMotion.Middle.Row131
import ConductorDescent.NineMotion.Middle.Row132
import ConductorDescent.NineMotion.Middle.Row133

/-!
# Testing the 188 profiles from masks 121 through 133
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty121 : Absent 121 134 := by
  have e121 := single_row row121
  have e122 := e121.join (single_row row122)
  have e123 := e122.join (single_row row123)
  have e124 := e123.join (single_row row124)
  have e125 := e124.join (single_row row125)
  have e126 := e125.join (single_row row126)
  have e127 := e126.join (single_row row127)
  have e128 := e127.join (single_row row128)
  have e129 := e128.join (single_row row129)
  have e130 := e129.join (single_row row130)
  have e131 := e130.join (single_row row131)
  have e132 := e131.join (single_row row132)
  have e133 := e132.join (single_row row133)
  refine e133.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
