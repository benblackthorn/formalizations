module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 2812 through 2813

On these systems seventeen free sign choices suffice.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_2812 : Interval 2812 1 :=
  interval (d := 17) (by decide +kernel)

theorem interval_2813 : Interval 2813 1 :=
  interval (d := 17) (by decide +kernel)

theorem range_2812 : Interval 2812 2 :=
  interval_2812
    |>.append interval_2813

end ConductorDescent.Refinement
