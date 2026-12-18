module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 384 through 767

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_384 : Interval 384 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_512 : Interval 512 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_640 : Interval 640 128 :=
  interval (d := 7) (by decide +kernel)

theorem range_384 : Interval 384 384 :=
  interval_384
    |>.append interval_512
    |>.append interval_640

end ConductorDescent.Refinement
