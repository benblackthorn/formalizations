module

public import ConductorDescent.Applications.SharedRegion
import ConductorDescent.Applications.Shared31At0
import ConductorDescent.Applications.Shared31At12
import ConductorDescent.Applications.Shared31At24
import ConductorDescent.Applications.Shared31At36
import ConductorDescent.Applications.Shared31At48
import ConductorDescent.Applications.Shared31At60
import ConductorDescent.Applications.Shared31At72
import ConductorDescent.Applications.Shared31At84
import ConductorDescent.Applications.Shared31At96
import ConductorDescent.Applications.Shared31At108
import ConductorDescent.Applications.Shared31At120
import ConductorDescent.Applications.Shared31At132
import ConductorDescent.Applications.Shared31At144
import ConductorDescent.Applications.Shared31At156
import ConductorDescent.Applications.Shared31At168
import ConductorDescent.Applications.Shared31At180
import ConductorDescent.Applications.Shared31At192
import ConductorDescent.Applications.Shared31At204
import ConductorDescent.Applications.Shared31At216
import ConductorDescent.Applications.Shared31At228
import ConductorDescent.Applications.Shared31At240
import ConductorDescent.Applications.Shared31At252
import ConductorDescent.Applications.Shared31At264
import ConductorDescent.Applications.Shared31At276
import ConductorDescent.Applications.Shared31At288
import ConductorDescent.Applications.Shared31At300
import ConductorDescent.Applications.Shared31At312
import ConductorDescent.Applications.Shared31At324
import ConductorDescent.Applications.Shared31At336
import ConductorDescent.Applications.Shared31At348
import ConductorDescent.Applications.Shared31At360
import ConductorDescent.Applications.Shared31At372
import ConductorDescent.Applications.Shared31At384
import ConductorDescent.Applications.Shared31At396
import ConductorDescent.Applications.Shared31At408
import ConductorDescent.Applications.Shared31At420
import ConductorDescent.Applications.Shared31At432
import ConductorDescent.Applications.Shared31At444
import ConductorDescent.Applications.Shared31At456

/-!
# The ordered interval of size 462

Join the blocks for intersection size 3 with 1 lower site.
-/

public section

namespace ConductorDescent.SharedSigns

theorem interval_3_1 : Region 0 462 1 3 := by
  exact (((((range_3_1_0.region.join range_3_1_12.region).join
    (range_3_1_24.region.join range_3_1_36.region)).join
    ((range_3_1_48.region.join range_3_1_60.region).join
    (range_3_1_72.region.join
    (range_3_1_84.region.join range_3_1_96.region)))).join
    (((range_3_1_108.region.join range_3_1_120.region).join
    (range_3_1_132.region.join
    (range_3_1_144.region.join range_3_1_156.region))).join
    ((range_3_1_168.region.join range_3_1_180.region).join
    (range_3_1_192.region.join
    (range_3_1_204.region.join range_3_1_216.region))))).join
    ((((range_3_1_228.region.join range_3_1_240.region).join
    (range_3_1_252.region.join
    (range_3_1_264.region.join range_3_1_276.region))).join
    ((range_3_1_288.region.join range_3_1_300.region).join
    (range_3_1_312.region.join
    (range_3_1_324.region.join range_3_1_336.region)))).join
    (((range_3_1_348.region.join range_3_1_360.region).join
    (range_3_1_372.region.join
    (range_3_1_384.region.join range_3_1_396.region))).join
    ((range_3_1_408.region.join range_3_1_420.region).join
    (range_3_1_432.region.join
    (range_3_1_444.region.join range_3_1_456.region))))))

end ConductorDescent.SharedSigns
