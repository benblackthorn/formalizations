module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 4352 through 4735

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_4352 : Interval 4352 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_4480 : Interval 4480 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_4608 : Interval 4608 128 :=
  interval (d := 7) (by decide +kernel)

theorem range_4352 : Interval 4352 384 :=
  interval_4352
    |>.append interval_4480
    |>.append interval_4608

end ConductorDescent.Refinement
