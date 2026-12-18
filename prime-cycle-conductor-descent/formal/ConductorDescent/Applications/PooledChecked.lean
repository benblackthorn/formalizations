module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.PooledCases
import ConductorDescent.Applications.PooledBatch1
import ConductorDescent.Applications.PooledBatch2
import ConductorDescent.Applications.PooledBatch3
import ConductorDescent.Applications.PooledBatch4
import ConductorDescent.Applications.PooledBatch5
import ConductorDescent.Applications.PooledBatch6

/-!
# Reassembling the support tests
-/

public section

namespace ConductorDescent.Pooled

theorem checked {x : List ℕ} (h : x ∈ catalog) : check x = true := by
  have hc : catalog.all check = true := by
    simp only [catalog, List.all_append, checked_1, checked_2, checked_3, checked_4,
      checked_5, checked_6, checked_7, checked_8, checked_9, checked_10, checked_11,
      checked_12, Bool.and_self]
  exact List.all_eq_true.mp hc x h

end ConductorDescent.Pooled
