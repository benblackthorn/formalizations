module

public import ConductorDescent.Applications.FoldedWindow

/-!
# Oriented restorations from address 118549

For each of 5440 supports, select no lower sites and one upper site
from two sets of size 3. Test 16,320 restorations.
-/

public section

namespace ConductorDescent.Folded

theorem block_1_0_118549 : Closed 118549 5440 3 0 1 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% ColumnBank.split) 16320 90
    ((delta% SparseRows.offer) (delta% Unequal.pieces) 118549 5440 6 1 0)), ?_⟩
  decide +kernel

end ConductorDescent.Folded
