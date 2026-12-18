module

public import ConductorDescent.Interval.ThirdPool

/-!
# No three-fibre pair for grades 0113 and 0235

Both rows include the marked zero.
-/

public section

namespace ConductorDescent.Interval.Third

theorem empty_113235 : pool ((1,1,3), (2,3,5)) = [] := by
  decide +kernel

end ConductorDescent.Interval.Third
