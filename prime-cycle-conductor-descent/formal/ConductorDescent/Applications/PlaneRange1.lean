module

public import ConductorDescent.Applications.PlaneSearch

/-!
# Checks of the signed four-class test, part 1

The intervals refer to the lexicographic code of the three
remaining labels after the choice of the generator.
-/

public section

namespace ConductorDescent.Plane

theorem range_0_1250 : interval 0 1250 = true := by
  decide +kernel

theorem range_1250_1433 : interval 1250 1433 = true := by
  decide +kernel

theorem range_1433_1434 : interval 1433 1434 = true := by
  decide +kernel

end ConductorDescent.Plane
