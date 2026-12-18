module

public import ConductorDescent.Applications.SharedRegion

/-!
# Equal-size restorations from address 11569

There are 270 ordered supports in this interval. Use the
subsets with no lower sites and one upper site. Check 2,160 restorations.
-/

public section

namespace ConductorDescent.SharedSigns

theorem range_1_0_11569 : Checked 11569 270 0 1 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% SignSearch.offer)
    (delta% SignSearch.reduce) (delta% SignSearch.pick) (delta% Unequal.pieces)
    11569 270 16 1 0), ?_⟩
  decide +kernel

end ConductorDescent.SharedSigns
