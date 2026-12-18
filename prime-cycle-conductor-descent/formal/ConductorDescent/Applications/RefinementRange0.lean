module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 0 through 383

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_0 : Interval 0 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_128 : Interval 128 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_256 : Interval 256 128 :=
  interval (d := 7) (by decide +kernel)

theorem range_0 : Interval 0 384 :=
  interval_0
    |>.append interval_128
    |>.append interval_256

end ConductorDescent.Refinement
