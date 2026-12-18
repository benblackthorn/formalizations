module

public import ConductorDescent.Applications.FoldedWindow

/-!
# Oriented restorations from address 27042

For each of 300 supports, select 1 lower and 4 upper sites
from two sets of size 7. Test 73,500 restorations.
-/

public section

namespace ConductorDescent.Folded

theorem block_5_1_27042 : Closed 27042 300 7 1 5 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% ColumnBank.split) 73500 90
    ((delta% SparseRows.offer) (delta% Unequal.pieces) 27042 300 14 5 1)), ?_⟩
  decide +kernel

end ConductorDescent.Folded
