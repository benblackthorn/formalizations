module

public import ConductorDescent.NineMotion.Unequal.HoleFamily

/-!
# The large-product count from 3840 through 4913

The subintervals limit the memory needed for one kernel check.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

theorem census_3840 : census 3840 128 = 12273 := by decide +kernel

theorem census_3968 : census 3968 128 = 18693 := by decide +kernel

theorem census_4096 : census 4096 128 = 13016 := by decide +kernel

theorem census_4224 : census 4224 128 = 11494 := by decide +kernel

theorem census_4352 : census 4352 128 = 4260 := by decide +kernel

theorem census_4480 : census 4480 128 = 5268 := by decide +kernel

theorem census_4608 : census 4608 128 = 33385 := by decide +kernel

theorem census_4736 : census 4736 128 = 87662 := by decide +kernel

theorem census_4864 : census 4864 50 = 4670 := by decide +kernel

end ConductorDescent.NineMotion.Unequal
