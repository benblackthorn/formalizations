module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 2688 through 2811

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_2688 : Interval 2688 124 :=
  interval (d := 7) (by decide +kernel)

end ConductorDescent.Refinement
