module

public import ConductorDescent.Applications.QuarterLists
import ConductorDescent.Applications.QuarterGroup171
import ConductorDescent.Applications.QuarterGroup172
import ConductorDescent.Applications.QuarterGroup174
import ConductorDescent.Applications.QuarterGroup176
import ConductorDescent.Applications.QuarterGroup177
import ConductorDescent.Applications.QuarterGroup178
import ConductorDescent.Applications.QuarterGroup179
import ConductorDescent.Applications.QuarterGroup180
import ConductorDescent.Applications.QuarterGroup181

/-!
# Closing comparisons 172 through 182

The proposed ordering of each list of panels is verified
against the entries obtained from the parity comparisons.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem closed10 : Closed groups10 := by
  have he : groups10 =
     [panel171, panel172, panel173, panel174, panel175, panel176] := by decide +kernel
  rw [he]
  apply addPanel shut171
  apply addPanel shut172
  apply addPanel shut173
  apply addPanel shut174
  apply addPanel shut175
  apply addPanel shut176
  exact closedNil

theorem closed11 : Closed groups11 := by
  have he : groups11 =
     [panel177, panel178] := by decide +kernel
  rw [he]
  apply addPanel shut177
  apply addPanel shut178
  exact closedNil

theorem closed12 : Closed groups12 := by
  have he : groups12 =
     [panel179, panel180] := by decide +kernel
  rw [he]
  apply addPanel shut179
  apply addPanel shut180
  exact closedNil

theorem closed13 : Closed groups13 := by
  have he : groups13 =
     [panel181] := by decide +kernel
  rw [he]
  apply addPanel shut181
  exact closedNil

end ConductorDescent.Pentagon.Quarter
