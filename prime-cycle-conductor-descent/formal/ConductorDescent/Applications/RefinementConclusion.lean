module

public import ConductorDescent.Applications.RefinementDense
public import ConductorDescent.Applications.DigitConclusion
import ConductorDescent.Applications.RefinementRange0
import ConductorDescent.Applications.RefinementRange384
import ConductorDescent.Applications.RefinementRange768
import ConductorDescent.Applications.RefinementRange1152
import ConductorDescent.Applications.RefinementRange1536
import ConductorDescent.Applications.RefinementRange1920
import ConductorDescent.Applications.RefinementRange2304
import ConductorDescent.Applications.RefinementRange2688
import ConductorDescent.Applications.RefinementRange2812
import ConductorDescent.Applications.RefinementRange2814
import ConductorDescent.Applications.RefinementRange2816
import ConductorDescent.Applications.RefinementRange3200
import ConductorDescent.Applications.RefinementRange3584
import ConductorDescent.Applications.RefinementRange3968
import ConductorDescent.Applications.RefinementRange4352
import ConductorDescent.Applications.RefinementRange4736
import ConductorDescent.Applications.RefinementRange5120

/-!
# Constant signs on each support in all 5232 systems
-/

public section

namespace ConductorDescent.Refinement

open Motion

open DigitCheck

theorem all_settled : Interval 0 5232 :=
  range_0
    |>.append range_384
    |>.append range_768
    |>.append range_1152
    |>.append range_1536
    |>.append range_1920
    |>.append range_2304
    |>.append interval_2688
    |>.append range_2812
    |>.append range_2814
    |>.append range_2816
    |>.append range_3200
    |>.append range_3584
    |>.append range_3968
    |>.append range_4352
    |>.append range_4736
    |>.append interval_5120

end ConductorDescent.Refinement
