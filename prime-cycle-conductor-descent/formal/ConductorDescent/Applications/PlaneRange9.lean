module

public import ConductorDescent.Applications.PlaneSearch

/-!
# Checks of the signed four-class test, part 9

The intervals refer to the lexicographic code of the three
remaining labels after the choice of the generator.
-/

public section

namespace ConductorDescent.Plane

theorem range_2162_2166 : interval 2162 2166 = true := by
  decide +kernel

theorem range_2166_2173 : interval 2166 2173 = true := by
  decide +kernel

theorem range_2173_2197 : interval 2173 2197 = true := by
  decide +kernel

end ConductorDescent.Plane
