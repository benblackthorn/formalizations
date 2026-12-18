module

public import ConductorDescent.Applications.SharedRegion

/-!
# Equal-size restorations from address 924

There are 35 ordered supports in this interval. Use every
subset of size 2 in the complement. Check 5,355 restorations.
-/

public section

namespace ConductorDescent.SharedSigns

theorem range_2_6_924 : Checked 924 35 6 2 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% SignSearch.offer)
    (delta% SignSearch.reduce) (delta% SignSearch.pick) (delta% Unequal.pieces)
    924 35 18 2 6), ?_⟩
  decide +kernel

end ConductorDescent.SharedSigns
