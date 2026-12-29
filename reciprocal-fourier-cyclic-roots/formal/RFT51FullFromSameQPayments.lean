module

public import RFT51NativePrintedStatements
public import Cyc22LengthTerms

import RFT51JointFromPayments
import RFT51NativeNearbyConformance
import Cyc22L198ArchivedPhysical

public section

namespace RF.CyclicRootRoles.T51.NativeSignedReceiver

open Cyc22.LengthInterface (SignedLedger Coverage roster)

/-- Same-q explicit payments produce the original full printed proposition.
The archived real balanced-flat carrier and the nearby comparison are
retained, not replaced by two scalar equalities or a reduced scheme. -/
theorem printed_full_of_same_q_payments
    (gross : SignedLedger At22.zeta) (loss : Coverage At22.zeta) : PrintedFull := by
  have whole := At22.printed_cyclic_of_payments gross loss
  have degree : GenericDegree := by
    obtain ⟨P, _, deg, _, _, _⟩ := whole.2.1
    exact ⟨P, deg⟩
  let C := RFPalomar.Boundary.cyclicArrangement 22
  have read : BoundaryRoster = C.balancedFlats := by
    ext R
    simpa only [BoundaryRoster, Finset.mem_filter, Finset.mem_univ, true_and]
      using native_guard_iff_archive R
  have archiveCount : C.balancedFlats.card = (roster At22.zeta).card := by
    simpa only [Fintype.card_coe] using
      Fintype.card_congr At22.Literal.archivedBalancedRoster
  have card : BoundaryRoster.card = 3968800 := by
    rw [read, archiveCount]
    exact loss
  exact ⟨whole.1.1, whole.1.2, degree, card, native_nearby_conformance⟩

end RF.CyclicRootRoles.T51.NativeSignedReceiver
