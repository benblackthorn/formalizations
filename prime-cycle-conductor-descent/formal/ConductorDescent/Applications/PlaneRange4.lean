module

public import ConductorDescent.Applications.PlaneSearch

/-!
# Checks of the signed four-class test, part 4

The intervals refer to the lexicographic code of the three
remaining labels after the choice of the generator.
-/

public section

namespace ConductorDescent.Plane

theorem range_1770_1798 : interval 1770 1798 = true := by
  decide +kernel

theorem range_1798_1809 : interval 1798 1809 = true := by
  decide +kernel

theorem range_1809_1927 : interval 1809 1927 = true := by
  decide +kernel

end ConductorDescent.Plane
