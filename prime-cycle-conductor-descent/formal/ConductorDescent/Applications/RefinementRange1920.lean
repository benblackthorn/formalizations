module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 1920 through 2303

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_1920 : Interval 1920 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_2048 : Interval 2048 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_2176 : Interval 2176 128 :=
  interval (d := 7) (by decide +kernel)

theorem range_1920 : Interval 1920 384 :=
  interval_1920
    |>.append interval_2048
    |>.append interval_2176

end ConductorDescent.Refinement
