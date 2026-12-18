module

public import ConductorDescent.Applications.FoldedWindow

/-!
# Oriented restorations from address 37023

For each of 7500 supports, select 0 lower and 3 upper sites
from two sets of size 5. Test 75,000 restorations.
-/

public section

namespace ConductorDescent.Folded

theorem block_3_0_37023 : Closed 37023 7500 5 0 3 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% ColumnBank.split) 75000 90
    ((delta% SparseRows.offer) (delta% Unequal.pieces) 37023 7500 10 3 0)), ?_⟩
  decide +kernel

end ConductorDescent.Folded
