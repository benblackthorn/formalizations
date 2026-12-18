module

public import ConductorDescent.Applications.SharedRegion
import ConductorDescent.Applications.Shared16At1018

/-!
# The ordered interval of size 213

One block covers intersection size 1 without a reflection.
-/

public section

namespace ConductorDescent.SharedSigns

theorem interval_1_6 : Region 1018 213 6 1 := by
  exact range_1_6_1018.region

end ConductorDescent.SharedSigns
