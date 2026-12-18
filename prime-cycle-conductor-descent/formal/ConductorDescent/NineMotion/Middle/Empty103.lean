module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row103
import ConductorDescent.NineMotion.Middle.Row104
import ConductorDescent.NineMotion.Middle.Row105
import ConductorDescent.NineMotion.Middle.Row106
import ConductorDescent.NineMotion.Middle.Row107
import ConductorDescent.NineMotion.Middle.Row108
import ConductorDescent.NineMotion.Middle.Row109
import ConductorDescent.NineMotion.Middle.Row110
import ConductorDescent.NineMotion.Middle.Row111
import ConductorDescent.NineMotion.Middle.Row112
import ConductorDescent.NineMotion.Middle.Row113
import ConductorDescent.NineMotion.Middle.Row114
import ConductorDescent.NineMotion.Middle.Row115
import ConductorDescent.NineMotion.Middle.Row116
import ConductorDescent.NineMotion.Middle.Row117
import ConductorDescent.NineMotion.Middle.Row118
import ConductorDescent.NineMotion.Middle.Row119
import ConductorDescent.NineMotion.Middle.Row120

/-!
# Testing the 185 profiles from masks 103 through 120
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty103 : Absent 103 121 := by
  have e103 := single_row row103
  have e104 := e103.join (single_row row104)
  have e105 := e104.join (single_row row105)
  have e106 := e105.join (single_row row106)
  have e107 := e106.join (single_row row107)
  have e108 := e107.join (single_row row108)
  have e109 := e108.join (single_row row109)
  have e110 := e109.join (single_row row110)
  have e111 := e110.join (single_row row111)
  have e112 := e111.join (single_row row112)
  have e113 := e112.join (single_row row113)
  have e114 := e113.join (single_row row114)
  have e115 := e114.join (single_row row115)
  have e116 := e115.join (single_row row116)
  have e117 := e116.join (single_row row117)
  have e118 := e117.join (single_row row118)
  have e119 := e118.join (single_row row119)
  have e120 := e119.join (single_row row120)
  refine e120.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
