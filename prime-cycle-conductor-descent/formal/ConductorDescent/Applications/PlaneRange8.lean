module

public import ConductorDescent.Applications.PlaneSearch

/-!
# Checks of the signed four-class test, part 8

The intervals refer to the lexicographic code of the three
remaining labels after the choice of the generator.
-/

public section

namespace ConductorDescent.Plane

theorem range_2124_2147 : interval 2124 2147 = true := by
  decide +kernel

theorem range_2147_2152 : interval 2147 2152 = true := by
  decide +kernel

theorem range_2152_2162 : interval 2152 2162 = true := by
  decide +kernel

end ConductorDescent.Plane
