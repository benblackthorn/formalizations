module

public import ConductorDescent.Applications.QuarterLists
import ConductorDescent.Applications.QuarterGroup118
import ConductorDescent.Applications.QuarterGroup121
import ConductorDescent.Applications.QuarterGroup123
import ConductorDescent.Applications.QuarterGroup126
import ConductorDescent.Applications.QuarterGroup129
import ConductorDescent.Applications.QuarterGroup132
import ConductorDescent.Applications.QuarterGroup135
import ConductorDescent.Applications.QuarterGroup140
import ConductorDescent.Applications.QuarterGroup144
import ConductorDescent.Applications.QuarterGroup146
import ConductorDescent.Applications.QuarterGroup148
import ConductorDescent.Applications.QuarterGroup150
import ConductorDescent.Applications.QuarterGroup152
import ConductorDescent.Applications.QuarterGroup154
import ConductorDescent.Applications.QuarterGroup155
import ConductorDescent.Applications.QuarterGroup156
import ConductorDescent.Applications.QuarterGroup157
import ConductorDescent.Applications.QuarterGroup162
import ConductorDescent.Applications.QuarterGroup163
import ConductorDescent.Applications.QuarterGroup165
import ConductorDescent.Applications.QuarterGroup166
import ConductorDescent.Applications.QuarterGroup167
import ConductorDescent.Applications.QuarterGroup170

/-!
# Closing comparisons 119 through 171

The proposed ordering of each list of panels is verified
against the entries obtained from the parity comparisons.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem closed6 : Closed groups6 := by
  have he : groups6 =
     [panel118, panel119, panel120, panel121, panel122, panel123, panel124,
      panel125, panel126, panel127, panel128, panel129, panel130, panel131,
      panel132, panel133, panel134, panel135, panel136, panel137, panel138,
      panel139, panel140, panel141, panel142, panel143, panel144, panel145,
      panel146, panel147, panel148, panel149, panel150, panel151, panel152,
      panel153] := by decide +kernel
  rw [he]
  apply addPanel shut118
  apply addPanel shut119
  apply addPanel shut120
  apply addPanel shut121
  apply addPanel shut122
  apply addPanel shut123
  apply addPanel shut124
  apply addPanel shut125
  apply addPanel shut126
  apply addPanel shut127
  apply addPanel shut128
  apply addPanel shut129
  apply addPanel shut130
  apply addPanel shut131
  apply addPanel shut132
  apply addPanel shut133
  apply addPanel shut134
  apply addPanel shut135
  apply addPanel shut136
  apply addPanel shut137
  apply addPanel shut138
  apply addPanel shut139
  apply addPanel shut140
  apply addPanel shut141
  apply addPanel shut142
  apply addPanel shut143
  apply addPanel shut144
  apply addPanel shut145
  apply addPanel shut146
  apply addPanel shut147
  apply addPanel shut148
  apply addPanel shut149
  apply addPanel shut150
  apply addPanel shut151
  apply addPanel shut152
  apply addPanel shut153
  exact closedNil

theorem closed7 : Closed groups7 := by
  have he : groups7 =
     [panel154, panel155, panel156, panel157, panel158, panel159, panel160,
      panel161, panel162] := by decide +kernel
  rw [he]
  apply addPanel shut154
  apply addPanel shut155
  apply addPanel shut156
  apply addPanel shut157
  apply addPanel shut158
  apply addPanel shut159
  apply addPanel shut160
  apply addPanel shut161
  apply addPanel shut162
  exact closedNil

theorem closed8 : Closed groups8 := by
  have he : groups8 =
     [panel163, panel164, panel165] := by decide +kernel
  rw [he]
  apply addPanel shut163
  apply addPanel shut164
  apply addPanel shut165
  exact closedNil

theorem closed9 : Closed groups9 := by
  have he : groups9 =
     [panel166, panel167, panel168, panel169, panel170] := by decide +kernel
  rw [he]
  apply addPanel shut166
  apply addPanel shut167
  apply addPanel shut168
  apply addPanel shut169
  apply addPanel shut170
  exact closedNil

end ConductorDescent.Pentagon.Quarter
