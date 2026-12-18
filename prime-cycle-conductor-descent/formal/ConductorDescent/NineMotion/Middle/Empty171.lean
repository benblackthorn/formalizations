module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row171
import ConductorDescent.NineMotion.Middle.Row172
import ConductorDescent.NineMotion.Middle.Row173
import ConductorDescent.NineMotion.Middle.Row174
import ConductorDescent.NineMotion.Middle.Row175
import ConductorDescent.NineMotion.Middle.Row176
import ConductorDescent.NineMotion.Middle.Row177
import ConductorDescent.NineMotion.Middle.Row178
import ConductorDescent.NineMotion.Middle.Row179
import ConductorDescent.NineMotion.Middle.Row180
import ConductorDescent.NineMotion.Middle.Row181
import ConductorDescent.NineMotion.Middle.Row182

/-!
# Testing the 138 profiles from masks 171 through 182
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty171 : Absent 171 183 := by
  have e171 := single_row row171
  have e172 := e171.join (single_row row172)
  have e173 := e172.join (single_row row173)
  have e174 := e173.join (single_row row174)
  have e175 := e174.join (single_row row175)
  have e176 := e175.join (single_row row176)
  have e177 := e176.join (single_row row177)
  have e178 := e177.join (single_row row178)
  have e179 := e178.join (single_row row179)
  have e180 := e179.join (single_row row180)
  have e181 := e180.join (single_row row181)
  have e182 := e181.join (single_row row182)
  refine e182.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
