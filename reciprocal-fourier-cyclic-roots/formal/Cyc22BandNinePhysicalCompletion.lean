module

public import Cyc22HistoricalWeight
public import Cyc22SquareKeelNineSupply

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace BandNine.NativeCompletion

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- The actual original ordered W_9 and the physical orbit-weighted sum
are the same same-root mass, including both directions. -/
theorem weighted_actual (q : C22ProjectiveRoot) : bandTotal 9=8712000 :=
  (HistoricalWeight.at_width q (s := 9)).trans
    (Cyc22.Rect.Grading.Regular.Keel.Basin.width_nine q.property)

end BandNine.NativeCompletion
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
