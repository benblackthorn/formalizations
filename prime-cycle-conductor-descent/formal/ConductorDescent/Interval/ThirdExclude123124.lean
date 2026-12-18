module

public import ConductorDescent.Interval.ThirdPool

/-!
# No three-fibre pair for grades 0123 and 0124

Both rows include the marked zero.
-/

public section

namespace ConductorDescent.Interval.Third

theorem empty_123124 : pool ((1,2,3), (1,2,4)) = [] := by
  decide +kernel

end ConductorDescent.Interval.Third
