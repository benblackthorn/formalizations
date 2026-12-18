module

public import ConductorDescent.Applications.QuarterLists
import ConductorDescent.Applications.QuarterGroup000
import ConductorDescent.Applications.QuarterGroup001
import ConductorDescent.Applications.QuarterGroup002
import ConductorDescent.Applications.QuarterGroup009
import ConductorDescent.Applications.QuarterGroup015
import ConductorDescent.Applications.QuarterGroup021
import ConductorDescent.Applications.QuarterGroup027
import ConductorDescent.Applications.QuarterGroup032
import ConductorDescent.Applications.QuarterGroup038
import ConductorDescent.Applications.QuarterGroup043
import ConductorDescent.Applications.QuarterGroup047
import ConductorDescent.Applications.QuarterGroup055
import ConductorDescent.Applications.QuarterGroup058
import ConductorDescent.Applications.QuarterGroup060
import ConductorDescent.Applications.QuarterGroup062

/-!
# Closing comparisons 1 through 63

The proposed ordering of each list of panels is verified
against the entries obtained from the parity comparisons.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem closed0 : Closed groups0 := by
  have he : groups0 =
     [panel0, panel1, panel2, panel3, panel4, panel5, panel6,
      panel7, panel8, panel9, panel10, panel11, panel12, panel13,
      panel14, panel15, panel16, panel17, panel18, panel19, panel20] := by decide +kernel
  rw [he]
  apply addPanel shut0
  apply addPanel shut1
  apply addPanel shut2
  apply addPanel shut3
  apply addPanel shut4
  apply addPanel shut5
  apply addPanel shut6
  apply addPanel shut7
  apply addPanel shut8
  apply addPanel shut9
  apply addPanel shut10
  apply addPanel shut11
  apply addPanel shut12
  apply addPanel shut13
  apply addPanel shut14
  apply addPanel shut15
  apply addPanel shut16
  apply addPanel shut17
  apply addPanel shut18
  apply addPanel shut19
  apply addPanel shut20
  exact closedNil

theorem closed1 : Closed groups1 := by
  have he : groups1 =
     [panel21, panel22, panel23, panel24, panel25, panel26, panel27,
      panel28, panel29, panel30, panel31, panel32, panel33, panel34,
      panel35, panel36, panel37, panel38, panel39, panel40, panel41,
      panel42, panel43, panel44, panel45, panel46] := by decide +kernel
  rw [he]
  apply addPanel shut21
  apply addPanel shut22
  apply addPanel shut23
  apply addPanel shut24
  apply addPanel shut25
  apply addPanel shut26
  apply addPanel shut27
  apply addPanel shut28
  apply addPanel shut29
  apply addPanel shut30
  apply addPanel shut31
  apply addPanel shut32
  apply addPanel shut33
  apply addPanel shut34
  apply addPanel shut35
  apply addPanel shut36
  apply addPanel shut37
  apply addPanel shut38
  apply addPanel shut39
  apply addPanel shut40
  apply addPanel shut41
  apply addPanel shut42
  apply addPanel shut43
  apply addPanel shut44
  apply addPanel shut45
  apply addPanel shut46
  exact closedNil

theorem closed2 : Closed groups2 := by
  have he : groups2 =
     [panel47, panel48, panel49, panel50, panel51, panel52, panel53,
      panel54, panel55, panel56, panel57, panel58, panel59, panel60,
      panel61, panel62] := by decide +kernel
  rw [he]
  apply addPanel shut47
  apply addPanel shut48
  apply addPanel shut49
  apply addPanel shut50
  apply addPanel shut51
  apply addPanel shut52
  apply addPanel shut53
  apply addPanel shut54
  apply addPanel shut55
  apply addPanel shut56
  apply addPanel shut57
  apply addPanel shut58
  apply addPanel shut59
  apply addPanel shut60
  apply addPanel shut61
  apply addPanel shut62
  exact closedNil

end ConductorDescent.Pentagon.Quarter
