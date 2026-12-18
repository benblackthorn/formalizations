module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 2304 through 2687

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_2304 : Interval 2304 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_2432 : Interval 2432 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_2560 : Interval 2560 128 :=
  interval (d := 7) (by decide +kernel)

theorem range_2304 : Interval 2304 384 :=
  interval_2304
    |>.append interval_2432
    |>.append interval_2560

end ConductorDescent.Refinement
