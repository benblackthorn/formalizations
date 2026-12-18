module

public import ConductorDescent.NineMotion.Unequal.HoleFamily

/-!
# The large-product count from 2560 through 3839

The subintervals limit the memory needed for one kernel check.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

theorem census_2560 : census 2560 128 = 10479 := by decide +kernel

theorem census_2688 : census 2688 128 = 22023 := by decide +kernel

theorem census_2816 : census 2816 128 = 12803 := by decide +kernel

theorem census_2944 : census 2944 128 = 6854 := by decide +kernel

theorem census_3072 : census 3072 128 = 10062 := by decide +kernel

theorem census_3200 : census 3200 128 = 29496 := by decide +kernel

theorem census_3328 : census 3328 128 = 17266 := by decide +kernel

theorem census_3456 : census 3456 128 = 5608 := by decide +kernel

theorem census_3584 : census 3584 128 = 5560 := by decide +kernel

theorem census_3712 : census 3712 128 = 10281 := by decide +kernel

end ConductorDescent.NineMotion.Unequal
