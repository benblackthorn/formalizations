module

public import ConductorDescent.Applications.SharedRegion

/-!
# Equal-size restorations from address 216

There are 12 ordered supports in this interval. Use the
subsets with 1 lower and 2 upper sites. Check 5,400 restorations.
-/

public section

namespace ConductorDescent.SharedSigns

theorem range_3_1_216 : Checked 216 12 1 3 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% SignSearch.offer)
    (delta% SignSearch.reduce) (delta% SignSearch.pick) (delta% Unequal.pieces)
    216 12 20 3 1), ?_⟩
  decide +kernel

end ConductorDescent.SharedSigns
