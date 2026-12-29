module

public import BHP7JointPlusData

import BHP7JointPlusPivot
import BHP7JointPlusMiddle
import BHP7JointPlusSchur0
import BHP7JointPlusSchur1
import BHP7JointPlusSchur2
import BHP7JointPlusSchur3
import BHP7JointPlusSchur4
import BHP7JointPlusSchur5

public section

namespace Butson.EightGap.Spin.JointPlus

open JointRows

theorem schur : ∀ x, RowCheck.Prefix data.schurL data.schurR x 12 := by
  have grid := cover6 (fun i => ∀ j k, schurBlock (tagged i j k))
    plane0 plane1 plane2 plane3 plane4 plane5
  exact fun x => finish12 data.schurL data.schurR x (coverJ schurBlock grid x)

/-- Joint angular pivot identities with 24 pivots, twelve free coordinates and scale 36. -/
noncomputable def ticket : Digits.Six.JointTicket true 24 12 36 :=
  data.ticket pivot middle schur

end Butson.EightGap.Spin.JointPlus
