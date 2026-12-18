module

public import ConductorDescent.Applications.FoldedWindow

/-!
# Oriented restorations from address 28842

For each of 144 supports, select 1 lower and 4 upper sites
from two sets of size 7. Test 35,280 restorations.
-/

public section

namespace ConductorDescent.Folded

theorem block_5_1_28842 : Closed 28842 144 7 1 5 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% ColumnBank.split) 35280 90
    ((delta% SparseRows.offer) (delta% Unequal.pieces) 28842 144 14 5 1)), ?_⟩
  decide +kernel

end ConductorDescent.Folded
