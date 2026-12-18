module

public import ConductorDescent.Applications.FoldedWindow

/-!
# Oriented restorations from address 46023

For each of 1500 supports, select 1 lower and 2 upper sites
from two sets of size 5. Test 75,000 restorations.
-/

public section

namespace ConductorDescent.Folded

theorem block_3_1_46023 : Closed 46023 1500 5 1 3 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% ColumnBank.split) 75000 90
    ((delta% SparseRows.offer) (delta% Unequal.pieces) 46023 1500 10 3 1)), ?_⟩
  decide +kernel

end ConductorDescent.Folded
