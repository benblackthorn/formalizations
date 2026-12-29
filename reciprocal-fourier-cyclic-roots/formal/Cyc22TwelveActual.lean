module

public import Cyc22PaleyAdjacentInput
import Cyc22TwelveAfterEight
import Cyc22TwelveSingleSevenCount

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

/-- The original strict-majority field of AdjFold.Input, with the same root throughout. -/
theorem actual_twelve (q : C22ProjectiveRoot) :
    ((other q).filter fun p => 6 < majority p.1).card = 9680 + 152460 + 72600 :=
  twelve_after_eight q (SingleSeven.count q)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
