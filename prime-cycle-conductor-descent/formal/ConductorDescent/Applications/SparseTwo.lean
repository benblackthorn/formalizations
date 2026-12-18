module

public import ConductorDescent.Applications.SparseWindow

/-!
# Restoring the common sites

For each of 145 signed differences, restore two of the eight
available sites. The kernel tests all 4,060 combinations.
-/

public section

namespace ConductorDescent.SparseRows

theorem two : Closed 68331 145 8 2 := by
  refine ⟨by decide, eval% ((delta% ColumnBank.split) 4060 90
    ((delta% offer) (delta% Unequal.pieces) 68331 145 8 2 6)), ?_⟩
  decide +kernel

end ConductorDescent.SparseRows
