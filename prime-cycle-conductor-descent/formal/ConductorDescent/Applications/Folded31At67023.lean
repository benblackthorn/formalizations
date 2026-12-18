module

public import ConductorDescent.Applications.FoldedWindow

/-!
# Oriented restorations from address 67023

For each of 1308 supports, select 1 lower and 2 upper sites
from two sets of size 5. Test 65,400 restorations.
-/

public section

namespace ConductorDescent.Folded

theorem block_3_1_67023 : Closed 67023 1308 5 1 3 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% ColumnBank.split) 65400 90
    ((delta% SparseRows.offer) (delta% Unequal.pieces) 67023 1308 10 3 1)), ?_⟩
  decide +kernel

end ConductorDescent.Folded
