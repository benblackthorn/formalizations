module

public import ConductorDescent.Applications.SparseWindow

/-!
# Restoring the common sites

At the 73 signed differences starting at 68476, restore 1 of
the 6 available sites. Test all 438 combinations.
-/

public section

namespace ConductorDescent.SparseRows

theorem one : Closed 68476 73 6 1 := by
  refine ⟨by decide, eval% ((delta% ColumnBank.split) 438 90
    ((delta% offer) (delta% Unequal.pieces) 68476 73 6 1 6)), ?_⟩
  decide +kernel

end ConductorDescent.SparseRows
