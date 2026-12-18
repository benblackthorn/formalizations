module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 1152 through 1535

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_1152 : Interval 1152 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_1280 : Interval 1280 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_1408 : Interval 1408 128 :=
  interval (d := 7) (by decide +kernel)

theorem range_1152 : Interval 1152 384 :=
  interval_1152
    |>.append interval_1280
    |>.append interval_1408

end ConductorDescent.Refinement
