module

public import ConductorDescent.Applications.SparseWindow

/-!
# Restoring the common sites

At the 14 signed differences starting at 23428, restore 5 of
the 14 available sites. Test all 28,028 combinations.
-/

public section

namespace ConductorDescent.SparseRows

theorem five320 : Closed 23428 14 14 5 := by
  refine ⟨by decide, eval% ((delta% ColumnBank.split) 28028 90
    ((delta% offer) (delta% Unequal.pieces) 23428 14 14 5 6)), ?_⟩
  decide +kernel

end ConductorDescent.SparseRows
