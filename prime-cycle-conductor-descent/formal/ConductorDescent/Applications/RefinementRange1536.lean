module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 1536 through 1919

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_1536 : Interval 1536 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_1664 : Interval 1664 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_1792 : Interval 1792 128 :=
  interval (d := 7) (by decide +kernel)

theorem range_1536 : Interval 1536 384 :=
  interval_1536
    |>.append interval_1664
    |>.append interval_1792

end ConductorDescent.Refinement
