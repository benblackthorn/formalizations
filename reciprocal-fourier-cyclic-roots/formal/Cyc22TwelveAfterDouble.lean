module

public import Cyc22PaleyAdjacentInput
public import Cyc22TwelvePartition
public import Cyc22TwelvePairCount

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Exact original AdjFold.Input.twelve field, with only the other two
    branch counts still required. This is not a constructor for all Input. -/
theorem twelve_after_double (q : C22ProjectiveRoot)
    (h8 : (branch q 8 0).card = 9680)
    (h7s : (branch q 7 0).card = 116160) :
    ((other q).filter fun p => 6 < majority p.1).card = 9680 + 152460 + 72600 :=
  twelve_of_branch_counts q h8 h7s (DoubleIndex.count q)

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
