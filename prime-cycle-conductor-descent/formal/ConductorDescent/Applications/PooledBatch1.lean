module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.PooledCases

/-!
# Checking support families 1 and 2
-/

public section

namespace ConductorDescent.Pooled

theorem checked_1 : group1.all check = true := by
  decide +kernel

theorem checked_2 : group2.all check = true := by
  decide +kernel

end ConductorDescent.Pooled
