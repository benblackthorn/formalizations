module

public import ConductorDescent.Applications.FoldedWindow

/-!
# Oriented restorations from address 29523

For each of 7500 supports, select 0 lower and 3 upper sites
from two sets of size 5. Test 75,000 restorations.
-/

public section

namespace ConductorDescent.Folded

theorem block_3_0_29523 : Closed 29523 7500 5 0 3 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% ColumnBank.split) 75000 90
    ((delta% SparseRows.offer) (delta% Unequal.pieces) 29523 7500 10 3 0)), ?_⟩
  decide +kernel

end ConductorDescent.Folded
