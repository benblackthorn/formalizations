module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.PooledCases

/-!
# Checking support families 7 and 8
-/

public section

namespace ConductorDescent.Pooled

theorem checked_7 : group7.all check = true := by
  decide +kernel

theorem checked_8 : group8.all check = true := by
  decide +kernel

end ConductorDescent.Pooled
