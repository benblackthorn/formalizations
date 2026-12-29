module

public import Cyc22TwelveAfterDouble
public import Cyc22TwelveEightCount

/-! Only the majority-seven, double-free branch remains for the original twelve field. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

theorem twelve_after_eight (q : C22ProjectiveRoot)
    (h7s : (branch q 7 0).card = 116160) :
    ((other q).filter fun p => 6 < majority p.1).card = 9680 + 152460 + 72600 :=
  twelve_after_double q (Eight.count q) h7s

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
