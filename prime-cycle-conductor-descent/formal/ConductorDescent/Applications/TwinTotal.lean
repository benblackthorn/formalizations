module

public import ConductorDescent.Applications.TwinAccounting
import ConductorDescent.Applications.TwinCount0
import ConductorDescent.Applications.TwinCount4096
import ConductorDescent.Applications.TwinCount8192
import ConductorDescent.Applications.TwinCount12288
import ConductorDescent.Applications.TwinCount16384
import ConductorDescent.Applications.TwinCount20480
import ConductorDescent.Applications.TwinCount23872
import ConductorDescent.Applications.TwinCount24598
import ConductorDescent.Applications.TwinCount24614
import ConductorDescent.Applications.TwinCount24630
import ConductorDescent.Applications.TwinCount24646
import ConductorDescent.Applications.TwinCount24662
import ConductorDescent.Applications.TwinCount24678
import ConductorDescent.Applications.TwinCount24694
import ConductorDescent.Applications.TwinCount24710
import ConductorDescent.Applications.TwinCount24726

/-!
# Total bound for the weighted masks

The checked intervals partition all proposed ten-sets.
-/

public section

namespace ConductorDescent.Twin

theorem total_count : Budget 0 24739 59803 :=
  count_0
    |>.append count_4096
    |>.append count_8192
    |>.append count_12288
    |>.append count_16384
    |>.append count_20480
    |>.append count_23872
    |>.append count_24598
    |>.append count_24614
    |>.append count_24630
    |>.append count_24646
    |>.append count_24662
    |>.append count_24678
    |>.append count_24694
    |>.append count_24710
    |>.append count_24726

end ConductorDescent.Twin
