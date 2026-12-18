module

public import ConductorDescent.Applications.PlaneSearch

/-!
# Checks of the signed four-class test, part 7

The intervals refer to the lexicographic code of the three
remaining labels after the choice of the generator.
-/

public section

namespace ConductorDescent.Plane

theorem range_2096_2109 : interval 2096 2109 = true := by
  decide +kernel

theorem range_2109_2123 : interval 2109 2123 = true := by
  decide +kernel

theorem range_2123_2124 : interval 2123 2124 = true := by
  decide +kernel

end ConductorDescent.Plane
