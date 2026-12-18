module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.PooledCases

/-!
# Checking support families 3 and 4
-/

public section

namespace ConductorDescent.Pooled

theorem checked_3 : group3.all check = true := by
  decide +kernel

theorem checked_4 : group4.all check = true := by
  decide +kernel

end ConductorDescent.Pooled
