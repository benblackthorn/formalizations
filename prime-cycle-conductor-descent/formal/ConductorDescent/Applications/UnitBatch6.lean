module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.UnitTest

/-!
# Multiplier tests for families 11 and 12
-/

public section

namespace ConductorDescent.UnitLift

open Pooled

theorem covered_11 : group11.all covered = true := by
  decide +kernel

theorem covered_12 : group12.all covered = true := by
  decide +kernel

end ConductorDescent.UnitLift
