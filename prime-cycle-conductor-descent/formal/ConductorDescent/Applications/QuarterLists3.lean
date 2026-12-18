module

public import ConductorDescent.Applications.QuarterLists
import ConductorDescent.Applications.QuarterGroup063
import ConductorDescent.Applications.QuarterGroup068
import ConductorDescent.Applications.QuarterGroup073
import ConductorDescent.Applications.QuarterGroup078
import ConductorDescent.Applications.QuarterGroup081
import ConductorDescent.Applications.QuarterGroup083
import ConductorDescent.Applications.QuarterGroup086
import ConductorDescent.Applications.QuarterGroup093
import ConductorDescent.Applications.QuarterGroup095
import ConductorDescent.Applications.QuarterGroup097
import ConductorDescent.Applications.QuarterGroup102
import ConductorDescent.Applications.QuarterGroup103
import ConductorDescent.Applications.QuarterGroup104
import ConductorDescent.Applications.QuarterGroup111

/-!
# Closing comparisons 64 through 118

The proposed ordering of each list of panels is verified
against the entries obtained from the parity comparisons.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

theorem closed3 : Closed groups3 := by
  have he : groups3 =
     [panel63, panel64, panel65, panel66, panel67, panel68, panel69,
      panel70, panel71, panel72, panel73, panel74, panel75, panel76,
      panel77, panel78, panel79, panel80, panel81, panel82] := by decide +kernel
  rw [he]
  apply addPanel shut63
  apply addPanel shut64
  apply addPanel shut65
  apply addPanel shut66
  apply addPanel shut67
  apply addPanel shut68
  apply addPanel shut69
  apply addPanel shut70
  apply addPanel shut71
  apply addPanel shut72
  apply addPanel shut73
  apply addPanel shut74
  apply addPanel shut75
  apply addPanel shut76
  apply addPanel shut77
  apply addPanel shut78
  apply addPanel shut79
  apply addPanel shut80
  apply addPanel shut81
  apply addPanel shut82
  exact closedNil

theorem closed4 : Closed groups4 := by
  have he : groups4 =
     [panel83, panel84, panel85, panel86, panel87, panel88, panel89,
      panel90, panel91, panel92, panel93, panel94, panel95, panel96] := by decide +kernel
  rw [he]
  apply addPanel shut83
  apply addPanel shut84
  apply addPanel shut85
  apply addPanel shut86
  apply addPanel shut87
  apply addPanel shut88
  apply addPanel shut89
  apply addPanel shut90
  apply addPanel shut91
  apply addPanel shut92
  apply addPanel shut93
  apply addPanel shut94
  apply addPanel shut95
  apply addPanel shut96
  exact closedNil

theorem closed5 : Closed groups5 := by
  have he : groups5 =
     [panel97, panel98, panel99, panel100, panel101, panel102, panel103,
      panel104, panel105, panel106, panel107, panel108, panel109, panel110,
      panel111, panel112, panel113, panel114, panel115, panel116, panel117] := by decide +kernel
  rw [he]
  apply addPanel shut97
  apply addPanel shut98
  apply addPanel shut99
  apply addPanel shut100
  apply addPanel shut101
  apply addPanel shut102
  apply addPanel shut103
  apply addPanel shut104
  apply addPanel shut105
  apply addPanel shut106
  apply addPanel shut107
  apply addPanel shut108
  apply addPanel shut109
  apply addPanel shut110
  apply addPanel shut111
  apply addPanel shut112
  apply addPanel shut113
  apply addPanel shut114
  apply addPanel shut115
  apply addPanel shut116
  apply addPanel shut117
  exact closedNil

end ConductorDescent.Pentagon.Quarter
