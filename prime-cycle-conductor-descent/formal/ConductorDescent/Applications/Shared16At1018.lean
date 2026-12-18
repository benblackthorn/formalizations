module

public import ConductorDescent.Applications.SharedRegion

/-!
# Equal-size restorations from address 1018

There are 213 ordered supports in this interval. Use every
subset of size 1 in the complement. Check 3,408 restorations.
-/

public section

namespace ConductorDescent.SharedSigns

theorem range_1_6_1018 : Checked 1018 213 6 1 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% SignSearch.offer)
    (delta% SignSearch.reduce) (delta% SignSearch.pick) (delta% Unequal.pieces)
    1018 213 16 1 6), ?_⟩
  decide +kernel

end ConductorDescent.SharedSigns
