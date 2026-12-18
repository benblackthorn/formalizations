module

public import ConductorDescent.Applications.SharedRegion

/-!
# Equal-size restorations from address 22235

There are 404 ordered supports in this interval. Use every
subset of size 0 in the complement. Check 404 restorations.
-/

public section

namespace ConductorDescent.SharedSigns

theorem range_0_6_22235 : Checked 22235 404 6 0 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% SignSearch.offer)
    (delta% SignSearch.reduce) (delta% SignSearch.pick) (delta% Unequal.pieces)
    22235 404 14 0 6), ?_⟩
  decide +kernel

end ConductorDescent.SharedSigns
