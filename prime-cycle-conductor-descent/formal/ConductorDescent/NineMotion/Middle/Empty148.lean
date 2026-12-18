module

public import ConductorDescent.NineMotion.Middle.Against
import ConductorDescent.NineMotion.Middle.Row148
import ConductorDescent.NineMotion.Middle.Row149
import ConductorDescent.NineMotion.Middle.Row150
import ConductorDescent.NineMotion.Middle.Row151
import ConductorDescent.NineMotion.Middle.Row152
import ConductorDescent.NineMotion.Middle.Row153
import ConductorDescent.NineMotion.Middle.Row154
import ConductorDescent.NineMotion.Middle.Row155
import ConductorDescent.NineMotion.Middle.Row156
import ConductorDescent.NineMotion.Middle.Row157

/-!
# Testing the 166 profiles from masks 148 through 157
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Rows

theorem empty148 : Absent 148 158 := by
  have e148 := single_row row148
  have e149 := e148.join (single_row row149)
  have e150 := e149.join (single_row row150)
  have e151 := e150.join (single_row row151)
  have e152 := e151.join (single_row row152)
  have e153 := e152.join (single_row row153)
  have e154 := e153.join (single_row row154)
  have e155 := e154.join (single_row row155)
  have e156 := e155.join (single_row row156)
  have e157 := e156.join (single_row row157)
  refine e157.none ?_
  decide +kernel

end ConductorDescent.NineMotion.Middle.Square
