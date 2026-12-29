module

public import Cyc22SquareFullCounts
public import Cyc22BandEightNativeFourSectorMass

import Cyc22PaleyBandSixFourLeft
import Cyc22BandSevenMajorityFiveCount

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

namespace NativeSignedReceiver

/-- The recovered proper-width source cones for six and seven, and the
conditional actual eight-sector join. The exact directed six-five filter
and the still separate ninth/tenth weighted receipts are explicit.
No central or adjacent-width input is needed to assemble this record. -/
theorem proper_bands (q : C22ProjectiveRoot)
    (h65 : BandEight.NativeFourSector.SixFiveInput q)
    (b9 : bandTotal 9 = 8712000) (b10 : bandTotal 10 = 29040000) : FiveBands :=
  (BandSix.four_left q).mpr
    ⟨BandSeven.MajorityFive.seventh q, BandEight.NativeFourSector.weighted q h65, b9, b10⟩

end NativeSignedReceiver

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
