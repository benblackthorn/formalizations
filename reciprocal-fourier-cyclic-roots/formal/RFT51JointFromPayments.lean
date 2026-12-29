module

public import RFT51JointLabelledLoss
import Cyc22L198DegreeInterface
import Cyc22L198MaskCensus
import Cyc22L198CutDirection
import Cyc22L198ReturnCover
import Cyc22EraseLiveThreeEntire

public section

namespace RF.CyclicRootRoles.At22

open Cyc22.LengthInterface (SignedLedger Coverage roster)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveBridge (radial_all)
open CompareAtlas (primitive)
open Literal (label_card direction_good direction_open all_special)

/-- At the original positive root, the two numerical claims remain explicit.
    The chosen roster member supplies a chart index, not point classification. -/
theorem printed_cyclic_of_payments
    (gross : SignedLedger zeta) (loss : Coverage zeta) : printedCyclicSchemes := by
  have card : (roster zeta).card = 3968800 := loss
  have pos : 0 < (roster zeta).card := by rw [card]; exact Nat.zero_lt_succ _
  obtain ⟨k⟩ := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp pos)
  exact printed_cyclic_of_labels gross loss label_card direction_good direction_open
    (all_special k (radial_all primitive) direction_good)

end RF.CyclicRootRoles.At22
