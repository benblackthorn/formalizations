module

public import ConductorDescent.Applications.SparseWindow

/-!
# Restoring the common sites

At the 40 signed differences starting at 23228, restore 5 of
the 14 available sites. Test all 80,080 combinations.
-/

public section

namespace ConductorDescent.SparseRows

theorem five120 : Closed 23228 40 14 5 := by
  refine ⟨by decide, eval% ((delta% ColumnBank.split) 80080 90
    ((delta% offer) (delta% Unequal.pieces) 23228 40 14 5 6)), ?_⟩
  decide +kernel

end ConductorDescent.SparseRows
