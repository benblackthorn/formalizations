module

public import Cyc22BandEightZeroColumnRepeatBranchCount
public import Cyc22BandEightSkewPositiveSufficiency

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open Legendre.Kary.Signed.Laurent.FourierNewton

attribute [local irreducible] skewNecessaryMasks

/-- The original ordered width-eight (6,5) branch with zero column
repeats has 242000 constant and 72600 skew positives at the same q. -/
theorem labelled_positives65NoColumnRepeat (q : C22ProjectiveRoot) :
    (positives65NoColumnRepeat q).card = 314600 :=
  positives65NoColumnRepeat_card q (fun _ h => skewNecessaryMasks_subset_positive q h)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
