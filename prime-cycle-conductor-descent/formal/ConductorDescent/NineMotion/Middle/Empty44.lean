module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row44
import ConductorDescent.NineMotion.Middle.Row45
import ConductorDescent.NineMotion.Middle.Row46
import ConductorDescent.NineMotion.Middle.Row47
import ConductorDescent.NineMotion.Middle.Row48
import ConductorDescent.NineMotion.Middle.Row49
import ConductorDescent.NineMotion.Middle.Row50
import ConductorDescent.NineMotion.Middle.Row51
import ConductorDescent.NineMotion.Middle.Row52
import ConductorDescent.NineMotion.Middle.Row53
import ConductorDescent.NineMotion.Middle.Row54
import ConductorDescent.NineMotion.Middle.Row55
import ConductorDescent.NineMotion.Middle.Row56
import ConductorDescent.NineMotion.Middle.Row57
import ConductorDescent.NineMotion.Middle.Row58
import ConductorDescent.NineMotion.Middle.Row59
import ConductorDescent.NineMotion.Middle.Row60
import ConductorDescent.NineMotion.Middle.Row61

/-!
# Testing the 184 profiles from masks 44 through 61
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty44 : Absent 44 62 := by
  have e44 := single_row row44
  have e45 := e44.join (single_row row45)
  have e46 := e45.join (single_row row46)
  have e47 := e46.join (single_row row47)
  have e48 := e47.join (single_row row48)
  have e49 := e48.join (single_row row49)
  have e50 := e49.join (single_row row50)
  have e51 := e50.join (single_row row51)
  have e52 := e51.join (single_row row52)
  have e53 := e52.join (single_row row53)
  have e54 := e53.join (single_row row54)
  have e55 := e54.join (single_row row55)
  have e56 := e55.join (single_row row56)
  have e57 := e56.join (single_row row57)
  have e58 := e57.join (single_row row58)
  have e59 := e58.join (single_row row59)
  have e60 := e59.join (single_row row60)
  have e61 := e60.join (single_row row61)
  refine e61.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
