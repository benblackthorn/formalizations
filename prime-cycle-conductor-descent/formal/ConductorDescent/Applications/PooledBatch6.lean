module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.PooledCases

/-!
# Checking support families 11 and 12
-/

public section

namespace ConductorDescent.Pooled

theorem checked_11 : group11.all check = true := by
  decide +kernel

theorem checked_12 : group12.all check = true := by
  decide +kernel

end ConductorDescent.Pooled
