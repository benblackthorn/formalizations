module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 3968 through 4351

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_3968 : Interval 3968 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_4096 : Interval 4096 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_4224 : Interval 4224 128 :=
  interval (d := 7) (by decide +kernel)

theorem range_3968 : Interval 3968 384 :=
  interval_3968
    |>.append interval_4096
    |>.append interval_4224

end ConductorDescent.Refinement
