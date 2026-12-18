module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.UnitTest

/-!
# Multiplier tests for families 3 and 4
-/

public section

namespace ConductorDescent.UnitLift

open Pooled

theorem covered_3 : group3.all covered = true := by
  decide +kernel

theorem covered_4 : group4.all covered = true := by
  decide +kernel

end ConductorDescent.UnitLift
