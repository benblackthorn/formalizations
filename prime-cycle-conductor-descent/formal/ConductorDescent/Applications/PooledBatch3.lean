module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.PooledCases

/-!
# Checking support families 5 and 6
-/

public section

namespace ConductorDescent.Pooled

theorem checked_5 : group5.all check = true := by
  decide +kernel

theorem checked_6 : group6.all check = true := by
  decide +kernel

end ConductorDescent.Pooled
