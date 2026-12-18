module

public import ConductorDescent.Applications.FoldedWindow

/-!
# Oriented restorations from address 93549

For each of 25000 supports, select no lower sites and one upper site
from two sets of size 3. Test 75,000 restorations.
-/

public section

namespace ConductorDescent.Folded

theorem block_1_0_93549 : Closed 93549 25000 3 0 1 := by
  refine ⟨by decide, by decide +kernel, eval% ((delta% ColumnBank.split) 75000 90
    ((delta% SparseRows.offer) (delta% Unequal.pieces) 93549 25000 6 1 0)), ?_⟩
  decide +kernel

end ConductorDescent.Folded
