module

public import ConductorDescent.Applications.PlaneSearch

/-!
# Checks of the signed four-class test, part 5

The intervals refer to the lexicographic code of the three
remaining labels after the choice of the generator.
-/

public section

namespace ConductorDescent.Plane

theorem range_1927_1939 : interval 1927 1939 = true := by
  decide +kernel

theorem range_1939_1953 : interval 1939 1953 = true := by
  decide +kernel

theorem range_1953_1965 : interval 1953 1965 = true := by
  decide +kernel

end ConductorDescent.Plane
