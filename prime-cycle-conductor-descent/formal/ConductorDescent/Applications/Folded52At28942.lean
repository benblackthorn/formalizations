module

public import ConductorDescent.Applications.FoldedWindow

/-!
# Oriented restorations from address 28942

For each of 44 supports, select 2 lower and 3 upper sites
from two sets of size 7. Test 32,340 restorations.
-/

public section

namespace ConductorDescent.Folded

theorem block_5_2_28942 : Closed 28942 44 7 2 5 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% ColumnBank.split) 32340 90
    ((delta% SparseRows.offer) (delta% Unequal.pieces) 28942 44 14 5 2)), ?_⟩
  decide +kernel

end ConductorDescent.Folded
