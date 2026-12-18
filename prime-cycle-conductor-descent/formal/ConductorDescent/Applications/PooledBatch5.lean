module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.PooledCases

/-!
# Checking support families 9 and 10
-/

public section

namespace ConductorDescent.Pooled

theorem checked_9 : group9.all check = true := by
  decide +kernel

theorem checked_10 : group10.all check = true := by
  decide +kernel

end ConductorDescent.Pooled
