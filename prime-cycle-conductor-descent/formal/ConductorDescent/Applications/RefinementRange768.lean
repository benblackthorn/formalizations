module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 768 through 1151

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_768 : Interval 768 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_896 : Interval 896 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_1024 : Interval 1024 128 :=
  interval (d := 7) (by decide +kernel)

theorem range_768 : Interval 768 384 :=
  interval_768
    |>.append interval_896
    |>.append interval_1024

end ConductorDescent.Refinement
