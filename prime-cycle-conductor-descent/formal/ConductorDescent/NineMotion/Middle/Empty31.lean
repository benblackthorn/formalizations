module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row31
import ConductorDescent.NineMotion.Middle.Row32
import ConductorDescent.NineMotion.Middle.Row33
import ConductorDescent.NineMotion.Middle.Row34
import ConductorDescent.NineMotion.Middle.Row35
import ConductorDescent.NineMotion.Middle.Row36
import ConductorDescent.NineMotion.Middle.Row37
import ConductorDescent.NineMotion.Middle.Row38
import ConductorDescent.NineMotion.Middle.Row39
import ConductorDescent.NineMotion.Middle.Row40
import ConductorDescent.NineMotion.Middle.Row41
import ConductorDescent.NineMotion.Middle.Row42
import ConductorDescent.NineMotion.Middle.Row43

/-!
# Testing the 188 profiles from masks 31 through 43
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty31 : Absent 31 44 := by
  have e31 := single_row row31
  have e32 := e31.join (single_row row32)
  have e33 := e32.join (single_row row33)
  have e34 := e33.join (single_row row34)
  have e35 := e34.join (single_row row35)
  have e36 := e35.join (single_row row36)
  have e37 := e36.join (single_row row37)
  have e38 := e37.join (single_row row38)
  have e39 := e38.join (single_row row39)
  have e40 := e39.join (single_row row40)
  have e41 := e40.join (single_row row41)
  have e42 := e41.join (single_row row42)
  have e43 := e42.join (single_row row43)
  refine e43.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
