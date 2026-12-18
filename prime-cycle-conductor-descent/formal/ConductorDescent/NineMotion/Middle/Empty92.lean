module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row92
import ConductorDescent.NineMotion.Middle.Row93
import ConductorDescent.NineMotion.Middle.Row94
import ConductorDescent.NineMotion.Middle.Row95
import ConductorDescent.NineMotion.Middle.Row96
import ConductorDescent.NineMotion.Middle.Row97
import ConductorDescent.NineMotion.Middle.Row98
import ConductorDescent.NineMotion.Middle.Row99
import ConductorDescent.NineMotion.Middle.Row100
import ConductorDescent.NineMotion.Middle.Row101
import ConductorDescent.NineMotion.Middle.Row102

/-!
# Testing the 182 profiles from masks 92 through 102
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty92 : Absent 92 103 := by
  have e92 := single_row row92
  have e93 := e92.join (single_row row93)
  have e94 := e93.join (single_row row94)
  have e95 := e94.join (single_row row95)
  have e96 := e95.join (single_row row96)
  have e97 := e96.join (single_row row97)
  have e98 := e97.join (single_row row98)
  have e99 := e98.join (single_row row99)
  have e100 := e99.join (single_row row100)
  have e101 := e100.join (single_row row101)
  have e102 := e101.join (single_row row102)
  refine e102.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
