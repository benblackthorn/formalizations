module

public import ConductorDescent.Applications.SharedRegion

/-!
# Equal-size restorations from address 360

There are 45 ordered supports in this interval. Use the
subsets with 0 lower and 3 upper sites. Check 5,400 restorations.
-/

public section

namespace ConductorDescent.SharedSigns

theorem range_3_0_360 : Checked 360 45 0 3 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% SignSearch.offer)
    (delta% SignSearch.reduce) (delta% SignSearch.pick) (delta% Unequal.pieces)
    360 45 20 3 0), ?_⟩
  decide +kernel

end ConductorDescent.SharedSigns
