module

public import ConductorDescent.Applications.SparseWindow

/-!
# Restoring the common sites

At the 250 signed differences starting at 29273, restore 3 of
the 10 available sites. Test all 30,000 combinations.
-/

public section

namespace ConductorDescent.SparseRows

theorem three : Closed 29273 250 10 3 := by
  refine ⟨by decide, eval% ((delta% ColumnBank.split) 30000 90
    ((delta% offer) (delta% Unequal.pieces) 29273 250 10 3 6)), ?_⟩
  decide +kernel

end ConductorDescent.SparseRows
