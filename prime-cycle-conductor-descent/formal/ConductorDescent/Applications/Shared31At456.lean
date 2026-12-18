module

public import ConductorDescent.Applications.SharedRegion

/-!
# Equal-size restorations from address 456

There are 6 ordered supports in this interval. Use the
subsets with 1 lower and 2 upper sites. Check 2,700 restorations.
-/

public section

namespace ConductorDescent.SharedSigns

theorem range_3_1_456 : Checked 456 6 1 3 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% SignSearch.offer)
    (delta% SignSearch.reduce) (delta% SignSearch.pick) (delta% Unequal.pieces)
    456 6 20 3 1), ?_⟩
  decide +kernel

end ConductorDescent.SharedSigns
