module

public import ConductorDescent.Applications.SharedRegion

/-!
# Equal-size restorations from address 22234

The masks are disjoint at this address. Read the weights directly
and check the unique restoration.
-/

public section

namespace ConductorDescent.SharedSigns

theorem range_0_6_22234 : Checked 22234 1 6 0 := by
  refine ⟨by decide, by decide +kernel, SignSearch.offer SignSearch.reduce SignSearch.pick
    Unequal.pieces 22234 1 14 0 6, ?_⟩
  decide +kernel

end ConductorDescent.SharedSigns
