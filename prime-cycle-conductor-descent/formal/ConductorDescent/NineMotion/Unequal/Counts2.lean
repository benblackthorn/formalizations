module

public import ConductorDescent.NineMotion.Unequal.HoleFamily

/-!
# The large-product count from 1280 through 2559

The subintervals limit the memory needed for one kernel check.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

theorem census_1280 : census 1280 128 = 9078 := by decide +kernel

theorem census_1408 : census 1408 128 = 22053 := by decide +kernel

theorem census_1536 : census 1536 128 = 8703 := by decide +kernel

theorem census_1664 : census 1664 128 = 7045 := by decide +kernel

theorem census_1792 : census 1792 128 = 6256 := by decide +kernel

theorem census_1920 : census 1920 128 = 12618 := by decide +kernel

theorem census_2048 : census 2048 128 = 7602 := by decide +kernel

theorem census_2176 : census 2176 128 = 56561 := by decide +kernel

theorem census_2304 : census 2304 128 = 7614 := by decide +kernel

theorem census_2432 : census 2432 128 = 10409 := by decide +kernel

end ConductorDescent.NineMotion.Unequal
