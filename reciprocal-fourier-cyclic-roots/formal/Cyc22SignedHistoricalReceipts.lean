module

public import Cyc22PhysicalEulerReadback
public import Cyc22DigitsLabelCentralFlatQuadSevenDirected
public import Cyc22PaleyAdjacentInput
public import Cyc22ProperBandReceipts

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open Cyc22.LengthInterface (SignedLedger)

namespace NativeSignedReceiver

open CentralFold.QuadJets.Seven

/-- Exact historical directed arithmetic with the recovered width-six,
width-seven and conditional width-eight physical suppliers. The central
Law, original AdjFold.Input, remaining directed six-five census, and
two later width sums remain genuine explicit inputs of this receiver. -/
theorem signed_from_proper_receipts (q : C22ProjectiveRoot)
    (law : Sixth.Law q) (adj : AdjFold.Input q)
    (h65 : BandEight.NativeFourSector.SixFiveInput q)
    (b9 : bandTotal 9 = 8712000) (b10 : bandTotal 10 = 29040000) :
    SignedLedger q.val := by
  have bands : FiveBands := proper_bands q h65 b9 b10
  obtain ⟨gross,_⟩ := Sixth.directed_at_six law adj bands
  exact signed_of_physical q gross

end NativeSignedReceiver

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
