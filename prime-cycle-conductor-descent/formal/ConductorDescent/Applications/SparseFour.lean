module

public import ConductorDescent.Applications.SparseWindow

/-!
# Restoring the common sites

For each of 170 signed differences, restore four of the twelve
available sites. The kernel tests all 84,150 combinations.
-/

public section

namespace ConductorDescent.SparseRows

theorem four : Closed 29103 170 12 4 := by
  refine ⟨by decide, eval% ((delta% ColumnBank.split) 84150 90
    ((delta% offer) (delta% Unequal.pieces) 29103 170 12 4 6)), ?_⟩
  decide +kernel

end ConductorDescent.SparseRows
