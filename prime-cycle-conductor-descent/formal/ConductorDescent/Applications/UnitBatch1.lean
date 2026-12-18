module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.UnitTest

/-!
# Multiplier tests for families 1 and 2
-/

public section

namespace ConductorDescent.UnitLift

open Pooled

theorem covered_1 : group1.all covered = true := by
  decide +kernel

theorem covered_2 : group2.all covered = true := by
  decide +kernel

end ConductorDescent.UnitLift
