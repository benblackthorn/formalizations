module

public import ConductorDescent.Applications.SharedRegion
import ConductorDescent.Applications.Shared26At924
import ConductorDescent.Applications.Shared26At959

/-!
# The ordered interval of size 47

Join the blocks for intersection size 2 without a reflection.
-/

public section

namespace ConductorDescent.SharedSigns

theorem interval_2_6 : Region 924 47 6 2 := by
  exact (range_2_6_924.region.join range_2_6_959.region)

end ConductorDescent.SharedSigns
