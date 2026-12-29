module

public import Cyc22AdjacentRepeatedInput
public import Cyc22PlaneCount

/-! Supply the plane field to the original initializer, leaving the two opposite row ranges. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

theorem from_flanks (q : C22ProjectiveRoot)
    (twelve : ((other q).filter fun p => 6 < majority p.1).card = 9680 + 152460 + 72600)
    (reverse : ((other q).filter fun p => ¬ 6 < majority p.1).card = 36300 + 48400) :
    Input q :=
  RepeatedJoin.fill_input q twelve reverse (plane_count q)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
