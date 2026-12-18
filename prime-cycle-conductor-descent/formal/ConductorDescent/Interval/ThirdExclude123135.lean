module

public import ConductorDescent.Interval.ThirdPool

/-!
# No three-fibre pair for grades 0123 and 0135

Both rows include the marked zero.
-/

public section

namespace ConductorDescent.Interval.Third

theorem empty_123135 : pool ((1,2,3), (1,3,5)) = [] := by
  decide +kernel

end ConductorDescent.Interval.Third
