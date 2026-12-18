module

public import ConductorDescent.NineMotion.Unequal.HoleFamily

/-!
# The large-product count from 0 through 1279

The subintervals limit the memory needed for one kernel check.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

theorem census_0 : census 0 128 = 105264 := by decide +kernel

theorem census_128 : census 128 128 = 49450 := by decide +kernel

theorem census_256 : census 256 128 = 109241 := by decide +kernel

theorem census_384 : census 384 128 = 12872 := by decide +kernel

theorem census_512 : census 512 128 = 10834 := by decide +kernel

theorem census_640 : census 640 128 = 8211 := by decide +kernel

theorem census_768 : census 768 128 = 38769 := by decide +kernel

theorem census_896 : census 896 128 = 7654 := by decide +kernel

theorem census_1024 : census 1024 128 = 20151 := by decide +kernel

theorem census_1152 : census 1152 128 = 5005 := by decide +kernel

end ConductorDescent.NineMotion.Unequal
