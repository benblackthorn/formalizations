module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 4736 through 5119

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_4736 : Interval 4736 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_4864 : Interval 4864 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_4992 : Interval 4992 128 :=
  interval (d := 7) (by decide +kernel)

theorem range_4736 : Interval 4736 384 :=
  interval_4736
    |>.append interval_4864
    |>.append interval_4992

end ConductorDescent.Refinement
