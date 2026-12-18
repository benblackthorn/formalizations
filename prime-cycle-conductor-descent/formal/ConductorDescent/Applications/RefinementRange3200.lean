module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 3200 through 3583

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_3200 : Interval 3200 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_3328 : Interval 3328 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_3456 : Interval 3456 128 :=
  interval (d := 7) (by decide +kernel)

theorem range_3200 : Interval 3200 384 :=
  interval_3200
    |>.append interval_3328
    |>.append interval_3456

end ConductorDescent.Refinement
