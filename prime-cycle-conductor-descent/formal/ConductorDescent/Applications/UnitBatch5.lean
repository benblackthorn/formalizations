module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.UnitTest

/-!
# Multiplier tests for families 9 and 10
-/

public section

namespace ConductorDescent.UnitLift

open Pooled

theorem covered_9 : group9.all covered = true := by
  decide +kernel

theorem covered_10 : group10.all covered = true := by
  decide +kernel

end ConductorDescent.UnitLift
