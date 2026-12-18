module

public import ConductorDescent.Applications.SharedRegion
import ConductorDescent.Applications.Shared30At0
import ConductorDescent.Applications.Shared30At45
import ConductorDescent.Applications.Shared30At90
import ConductorDescent.Applications.Shared30At135
import ConductorDescent.Applications.Shared30At180
import ConductorDescent.Applications.Shared30At225
import ConductorDescent.Applications.Shared30At270
import ConductorDescent.Applications.Shared30At315
import ConductorDescent.Applications.Shared30At360
import ConductorDescent.Applications.Shared30At405
import ConductorDescent.Applications.Shared30At450

/-!
# The ordered interval of size 462

Join the blocks for intersection size 3 with 0 lower sites.
-/

public section

namespace ConductorDescent.SharedSigns

theorem interval_3_0 : Region 0 462 0 3 := by
  exact (((range_3_0_0.region.join range_3_0_45.region).join
    (range_3_0_90.region.join
    (range_3_0_135.region.join range_3_0_180.region))).join
    ((range_3_0_225.region.join
    (range_3_0_270.region.join range_3_0_315.region)).join
    (range_3_0_360.region.join
    (range_3_0_405.region.join range_3_0_450.region))))

end ConductorDescent.SharedSigns
