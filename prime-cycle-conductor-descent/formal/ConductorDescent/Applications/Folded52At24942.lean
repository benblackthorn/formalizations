module

public import ConductorDescent.Applications.FoldedWindow

/-!
# Oriented restorations from address 24942

For each of 100 supports, select 2 lower and 3 upper sites
from two sets of size 7. Test 73,500 restorations.
-/

public section

namespace ConductorDescent.Folded

theorem block_5_2_24942 : Closed 24942 100 7 2 5 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% ColumnBank.split) 73500 90
    ((delta% SparseRows.offer) (delta% Unequal.pieces) 24942 100 14 5 2)), ?_⟩
  decide +kernel

end ConductorDescent.Folded
