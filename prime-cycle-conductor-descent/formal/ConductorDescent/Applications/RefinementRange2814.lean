module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 2814 through 2815

On these systems seventeen free sign choices suffice.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_2814 : Interval 2814 1 :=
  interval (d := 17) (by decide +kernel)

theorem interval_2815 : Interval 2815 1 :=
  interval (d := 17) (by decide +kernel)

theorem range_2814 : Interval 2814 2 :=
  interval_2814
    |>.append interval_2815

end ConductorDescent.Refinement
