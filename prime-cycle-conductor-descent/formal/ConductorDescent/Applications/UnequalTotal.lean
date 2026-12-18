module

import ConductorDescent.Applications.UnequalCount33
import ConductorDescent.Applications.UnequalCount57
public import ConductorDescent.Applications.UnequalCount81
import ConductorDescent.Applications.UnequalCount105
import ConductorDescent.Applications.UnequalCount129
import ConductorDescent.Applications.UnequalCount153
import ConductorDescent.Applications.UnequalCount176
import ConductorDescent.Applications.UnequalCount180

/-!
# All five-set anchors

The interval starts after the four-site anchors and ends
at the start of the nine-site anchors.
-/

public section

namespace ConductorDescent.Unequal

theorem total : Budget 33 150 124000 :=
  count_33
    |>.append count_57
    |>.append count_81
    |>.append count_105
    |>.append count_129
    |>.append count_153
    |>.append count_176
    |>.append count_180

end ConductorDescent.Unequal
