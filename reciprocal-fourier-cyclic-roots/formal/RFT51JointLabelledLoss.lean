module

public import Cyc22L198Together
public import Cyc22LengthTerms
public import Cyc22EraseLiveBillGenericInterface
import Cyc22L198GenericBridge
import Cyc22L198ProductNet
import RFT51JointLengthFromPayments

public section

namespace RF.CyclicRootRoles.At22

open Cyc22.LengthInterface
  (SignedLedger Coverage roster printed_lengths_of_payments)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread.Compare
open CompareAtlas (primitive open_iff_signed)

/-- Conjoin the two quotient lengths with the open degree and the full
    labelled special-fibre assertion on a single charged pencil. -/
theorem printed_cyclic_of_labels
    (gross : SignedLedger zeta) (loss : Coverage zeta)
    (same : labels.card = (roster zeta).card) {h : Weight}
    (good : charged h) (hit : pencilMeets Audit.discriminant h)
    (points : labelledSpecial h) : printedCyclicSchemes := by
  have pair : PrintedLengths := printed_lengths_of_payments primitive gross loss
  have count : labels.card = 3968800 :=
    same.trans (show (roster zeta).card = 3968800 from loss)
  have net : fibreLength central 495304294056 :=
    (ProductNet.length_iff 495304294056).mp pair.2
  unfold printedCyclicSchemes printedBoundary degreeAndLoss
  refine ⟨pair, ⟨Audit.discriminant, h, open_iff_signed.mpr gross, good, hit, points⟩,
    count, net.1, ?_⟩
  rw [net.2, count]

end RF.CyclicRootRoles.At22
