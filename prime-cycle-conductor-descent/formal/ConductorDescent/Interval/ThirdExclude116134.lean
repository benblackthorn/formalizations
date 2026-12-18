module

public import ConductorDescent.Interval.ThirdPool

/-!
# No three-fibre pair for grades 0116 and 0134

Both rows include the marked zero.
-/

public section

namespace ConductorDescent.Interval.Third

theorem empty_116134 : pool ((1,1,6), (1,3,4)) = [] := by
  decide +kernel

end ConductorDescent.Interval.Third
