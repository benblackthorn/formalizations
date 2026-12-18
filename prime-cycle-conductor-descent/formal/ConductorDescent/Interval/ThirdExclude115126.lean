module

public import ConductorDescent.Interval.ThirdPool

/-!
# No three-fibre pair for grades 0115 and 0126

Both rows include the marked zero.
-/

public section

namespace ConductorDescent.Interval.Third

theorem empty_115126 : pool ((1,1,5), (1,2,6)) = [] := by
  decide +kernel

end ConductorDescent.Interval.Third
