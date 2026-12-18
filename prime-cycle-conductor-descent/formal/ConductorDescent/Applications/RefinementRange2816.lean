module

public import ConductorDescent.Applications.RefinementCheck

/-!
# Signed systems 2816 through 3199

Use the common bound of seven free sign choices.
-/

public section

namespace ConductorDescent.Refinement

theorem interval_2816 : Interval 2816 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_2944 : Interval 2944 128 :=
  interval (d := 7) (by decide +kernel)

theorem interval_3072 : Interval 3072 128 :=
  interval (d := 7) (by decide +kernel)

theorem range_2816 : Interval 2816 384 :=
  interval_2816
    |>.append interval_2944
    |>.append interval_3072

end ConductorDescent.Refinement
