module

public import ConductorDescent.Applications.SharedRegion

/-!
# Equal-size restorations from address 450

There are 12 ordered supports in this interval. Use the
subsets with 0 lower and 3 upper sites. Check 1,440 restorations.
-/

public section

namespace ConductorDescent.SharedSigns

theorem range_3_0_450 : Checked 450 12 0 3 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% SignSearch.offer)
    (delta% SignSearch.reduce) (delta% SignSearch.pick) (delta% Unequal.pieces)
    450 12 20 3 0), ?_⟩
  decide +kernel

end ConductorDescent.SharedSigns
