module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 3584 through 3967

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_3584 : Interval 3584 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_3712 : Interval 3712 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_3840 : Interval 3840 128 :=
  interval (d := 7) (by decide +kernel)

theorem range_3584 : Interval 3584 384 :=
  interval_3584
    |>.append interval_3712
    |>.append interval_3840

end ConductorDescent.Refinement
