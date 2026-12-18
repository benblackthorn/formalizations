module

public import ConductorDescent.Applications.SharedRegion

/-!
# Equal-size restorations from address 2119

There are 675 ordered supports in this interval. Use the
subsets with no lower sites and one upper site. Check 5,400 restorations.
-/

public section

namespace ConductorDescent.SharedSigns

theorem range_1_0_2119 : Checked 2119 675 0 1 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% SignSearch.offer)
    (delta% SignSearch.reduce) (delta% SignSearch.pick) (delta% Unequal.pieces)
    2119 675 16 1 0), ?_⟩
  decide +kernel

end ConductorDescent.SharedSigns
