module

public import ConductorDescent.Interval.ThirdPool

/-!
# No three-fibre pair for grades 0114 and 0235

Both rows include the marked zero.
-/

public section

namespace ConductorDescent.Interval.Third

theorem empty_114235 : pool ((1,1,4), (2,3,5)) = [] := by
  decide +kernel

end ConductorDescent.Interval.Third
