module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row134
import ConductorDescent.NineMotion.Middle.Row135
import ConductorDescent.NineMotion.Middle.Row136
import ConductorDescent.NineMotion.Middle.Row137
import ConductorDescent.NineMotion.Middle.Row138
import ConductorDescent.NineMotion.Middle.Row139
import ConductorDescent.NineMotion.Middle.Row140
import ConductorDescent.NineMotion.Middle.Row141
import ConductorDescent.NineMotion.Middle.Row142
import ConductorDescent.NineMotion.Middle.Row143
import ConductorDescent.NineMotion.Middle.Row144
import ConductorDescent.NineMotion.Middle.Row145
import ConductorDescent.NineMotion.Middle.Row146
import ConductorDescent.NineMotion.Middle.Row147

/-!
# Testing the 181 profiles from masks 134 through 147
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty134 : Absent 134 148 := by
  have e134 := single_row row134
  have e135 := e134.join (single_row row135)
  have e136 := e135.join (single_row row136)
  have e137 := e136.join (single_row row137)
  have e138 := e137.join (single_row row138)
  have e139 := e138.join (single_row row139)
  have e140 := e139.join (single_row row140)
  have e141 := e140.join (single_row row141)
  have e142 := e141.join (single_row row142)
  have e143 := e142.join (single_row row143)
  have e144 := e143.join (single_row row144)
  have e145 := e144.join (single_row row145)
  have e146 := e145.join (single_row row146)
  have e147 := e146.join (single_row row147)
  refine e147.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
