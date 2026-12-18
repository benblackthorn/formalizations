module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row158
import ConductorDescent.NineMotion.Middle.Row159
import ConductorDescent.NineMotion.Middle.Row160
import ConductorDescent.NineMotion.Middle.Row161
import ConductorDescent.NineMotion.Middle.Row162
import ConductorDescent.NineMotion.Middle.Row163
import ConductorDescent.NineMotion.Middle.Row164
import ConductorDescent.NineMotion.Middle.Row165
import ConductorDescent.NineMotion.Middle.Row166
import ConductorDescent.NineMotion.Middle.Row167
import ConductorDescent.NineMotion.Middle.Row168
import ConductorDescent.NineMotion.Middle.Row169
import ConductorDescent.NineMotion.Middle.Row170

/-!
# Testing the 190 profiles from masks 158 through 170
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty158 : Absent 158 171 := by
  have e158 := single_row row158
  have e159 := e158.join (single_row row159)
  have e160 := e159.join (single_row row160)
  have e161 := e160.join (single_row row161)
  have e162 := e161.join (single_row row162)
  have e163 := e162.join (single_row row163)
  have e164 := e163.join (single_row row164)
  have e165 := e164.join (single_row row165)
  have e166 := e165.join (single_row row166)
  have e167 := e166.join (single_row row167)
  have e168 := e167.join (single_row row168)
  have e169 := e168.join (single_row row169)
  have e170 := e169.join (single_row row170)
  refine e170.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
