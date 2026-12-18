module

public import ConductorDescent.Applications.SparseWindow

/-!
# The eleven disjoint pairs

The left mask has fifteen sites and the right mask five. With
empty intersection the signed supports already determine both
sets. The eleven short certificates are checked directly.
-/

public section

namespace ConductorDescent.SparseRows

theorem empty : Closed 123989 11 4 0 := by
  refine ⟨by decide, ColumnBank.split 11 90 (offer Unequal.pieces 123989 11 4 0 6), ?_⟩
  decide +kernel

end ConductorDescent.SparseRows
