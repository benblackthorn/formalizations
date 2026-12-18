module

public import ConductorDescent.Applications.PlaneSearch

/-!
# Checks of the signed four-class test, part 2

The intervals refer to the lexicographic code of the three
remaining labels after the choice of the generator.
-/

public section

namespace ConductorDescent.Plane

theorem range_1434_1588 : interval 1434 1588 = true := by
  decide +kernel

theorem range_1588_1601 : interval 1588 1601 = true := by
  decide +kernel

theorem range_1601_1615 : interval 1601 1615 = true := by
  decide +kernel

end ConductorDescent.Plane
