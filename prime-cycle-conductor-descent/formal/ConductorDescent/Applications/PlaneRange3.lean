module

public import ConductorDescent.Applications.PlaneSearch

/-!
# Checks of the signed four-class test, part 3

The intervals refer to the lexicographic code of the three
remaining labels after the choice of the generator.
-/

public section

namespace ConductorDescent.Plane

theorem range_1615_1616 : interval 1615 1616 = true := by
  decide +kernel

theorem range_1616_1758 : interval 1616 1758 = true := by
  decide +kernel

theorem range_1758_1770 : interval 1758 1770 = true := by
  decide +kernel

end ConductorDescent.Plane
