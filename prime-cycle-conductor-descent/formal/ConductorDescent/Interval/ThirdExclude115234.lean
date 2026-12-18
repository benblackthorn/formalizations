module

public import ConductorDescent.Interval.ThirdPool

/-!
# No three-fibre pair for grades 0115 and 0234

Both rows include the marked zero.
-/

public section

namespace ConductorDescent.Interval.Third

theorem empty_115234 : pool ((1,1,5), (2,3,4)) = [] := by
  decide +kernel

end ConductorDescent.Interval.Third
