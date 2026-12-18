module

public import ConductorDescent.Applications.SharedRegion

/-!
# Equal-size restorations from address 959

There are 12 ordered supports in this interval. Use every
subset of size 2 in the complement. Check 1,836 restorations.
-/

public section

namespace ConductorDescent.SharedSigns

theorem range_2_6_959 : Checked 959 12 6 2 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% SignSearch.offer)
    (delta% SignSearch.reduce) (delta% SignSearch.pick) (delta% Unequal.pieces)
    959 12 18 2 6), ?_⟩
  decide +kernel

end ConductorDescent.SharedSigns
