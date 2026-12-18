module

public import ConductorDescent.Applications.PooledCatalog
public import ConductorDescent.Applications.UnitTest

/-!
# Multiplier tests for families 5 and 6
-/

public section

namespace ConductorDescent.UnitLift

open Pooled

theorem covered_5 : group5.all covered = true := by
  decide +kernel

theorem covered_6 : group6.all covered = true := by
  decide +kernel

end ConductorDescent.UnitLift
