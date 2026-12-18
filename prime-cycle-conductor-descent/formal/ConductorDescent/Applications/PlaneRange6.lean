module

public import ConductorDescent.Applications.PlaneSearch

/-!
# Checks of the signed four-class test, part 6

The intervals refer to the lexicographic code of the three
remaining labels after the choice of the generator.
-/

public section

namespace ConductorDescent.Plane

theorem range_1965_1966 : interval 1965 1966 = true := by
  decide +kernel

theorem range_1966_1992 : interval 1966 1992 = true := by
  decide +kernel

theorem range_1992_2096 : interval 1992 2096 = true := by
  decide +kernel

end ConductorDescent.Plane
