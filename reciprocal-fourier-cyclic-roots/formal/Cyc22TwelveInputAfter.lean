module

public import Cyc22PaleyAdjacentInput
import Cyc22PlaneInput
import Cyc22TwelveActual

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold

/-- The original record at q, with exactly the original reverse field open. -/
theorem input_after_twelve (q : C22ProjectiveRoot)
    (reverse : ((other q).filter fun p => ¬ 6 < majority p.1).card = 36300 + 48400) :
    Input q :=
  Plane.from_flanks q (Twelve.actual_twelve q) reverse

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold
