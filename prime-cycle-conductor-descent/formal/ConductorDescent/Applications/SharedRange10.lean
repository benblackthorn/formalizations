module

public import ConductorDescent.Applications.SharedRegion
import ConductorDescent.Applications.Shared10At1444
import ConductorDescent.Applications.Shared10At2119
import ConductorDescent.Applications.Shared10At2794
import ConductorDescent.Applications.Shared10At3469
import ConductorDescent.Applications.Shared10At4144
import ConductorDescent.Applications.Shared10At4819
import ConductorDescent.Applications.Shared10At5494
import ConductorDescent.Applications.Shared10At6169
import ConductorDescent.Applications.Shared10At6844
import ConductorDescent.Applications.Shared10At7519
import ConductorDescent.Applications.Shared10At8194
import ConductorDescent.Applications.Shared10At8869
import ConductorDescent.Applications.Shared10At9544
import ConductorDescent.Applications.Shared10At10219
import ConductorDescent.Applications.Shared10At10894
import ConductorDescent.Applications.Shared10At11569

/-!
# The ordered interval of size 10395

Join the blocks for intersection size 1 with 0 lower sites.
-/

public section

namespace ConductorDescent.SharedSigns

theorem interval_1_0 : Region 1444 10395 0 1 := by
  exact ((((range_1_0_1444.region.join range_1_0_2119.region).join
    (range_1_0_2794.region.join range_1_0_3469.region)).join
    ((range_1_0_4144.region.join range_1_0_4819.region).join
    (range_1_0_5494.region.join range_1_0_6169.region))).join
    (((range_1_0_6844.region.join range_1_0_7519.region).join
    (range_1_0_8194.region.join range_1_0_8869.region)).join
    ((range_1_0_9544.region.join range_1_0_10219.region).join
    (range_1_0_10894.region.join range_1_0_11569.region))))

end ConductorDescent.SharedSigns
