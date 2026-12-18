module

public import ConductorDescent.Applications.FoldedWindow

/-!
# Oriented restorations from address 27042

For each of 1944 supports, select 0 lower and 5 upper sites
from two sets of size 7. Test 40,824 restorations.
-/

public section

namespace ConductorDescent.Folded

theorem block_5_0_27042 : Closed 27042 1944 7 0 5 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% ColumnBank.split) 40824 90
    ((delta% SparseRows.offer) (delta% Unequal.pieces) 27042 1944 14 5 0)), ?_⟩
  decide +kernel

end ConductorDescent.Folded
