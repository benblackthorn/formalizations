module

public import ConductorDescent.Applications.SharedRegion
import ConductorDescent.Applications.Shared06At22234
import ConductorDescent.Applications.Shared06At22235

/-!
# The ordered interval of size 405

Join the blocks for intersection size 0 without a reflection.
-/

public section

namespace ConductorDescent.SharedSigns

theorem interval_0_6 : Region 22234 405 6 0 := by
  exact (range_0_6_22234.region.join range_0_6_22235.region)

end ConductorDescent.SharedSigns
