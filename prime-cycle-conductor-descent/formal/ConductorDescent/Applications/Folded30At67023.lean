module

public import ConductorDescent.Applications.FoldedWindow

/-!
# Oriented restorations from address 67023

For each of 1308 supports, select 0 lower and 3 upper sites
from two sets of size 5. Test 13,080 restorations.
-/

public section

namespace ConductorDescent.Folded

theorem block_3_0_67023 : Closed 67023 1308 5 0 3 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% ColumnBank.split) 13080 90
    ((delta% SparseRows.offer) (delta% Unequal.pieces) 67023 1308 10 3 0)), ?_⟩
  decide +kernel

end ConductorDescent.Folded
