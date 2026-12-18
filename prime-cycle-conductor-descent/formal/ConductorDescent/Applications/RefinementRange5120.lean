module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 5120 through 5231

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_5120 : Interval 5120 112 :=
  interval (d := 7) (by decide +kernel)

end ConductorDescent.Refinement
