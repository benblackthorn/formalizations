module

public import ConductorDescent.Applications.FoldedWindow

/-!
# Oriented restorations from address 23442

For each of 3600 supports, select 0 lower and 5 upper sites
from two sets of size 7. Test 75,600 restorations.
-/

public section

namespace ConductorDescent.Folded

theorem block_5_0_23442 : Closed 23442 3600 7 0 5 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% ColumnBank.split) 75600 90
    ((delta% SparseRows.offer) (delta% Unequal.pieces) 23442 3600 14 5 0)), ?_⟩
  decide +kernel

end ConductorDescent.Folded
