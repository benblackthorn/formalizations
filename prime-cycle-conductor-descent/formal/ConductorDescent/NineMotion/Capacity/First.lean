module

public import ConductorDescent.NineMotion.Capacity.Rows

/-!
# Testing the small-factor masks from 0 through 47

Each test takes every nonzero dilation of the given masks.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

theorem masks_0 : test 0 4 = 0 := by decide +kernel

theorem masks_4 : test 4 4 = 0 := by decide +kernel

theorem masks_8 : test 8 4 = 0 := by decide +kernel

theorem masks_12 : test 12 4 = 0 := by decide +kernel

theorem masks_16 : test 16 4 = 0 := by decide +kernel

theorem masks_20 : test 20 4 = 0 := by decide +kernel

theorem masks_24 : test 24 4 = 0 := by decide +kernel

theorem masks_28 : test 28 4 = 0 := by decide +kernel

theorem masks_32 : test 32 4 = 0 := by decide +kernel

theorem masks_36 : test 36 4 = 0 := by decide +kernel

theorem masks_40 : test 40 4 = 0 := by decide +kernel

theorem masks_44 : test 44 4 = 0 := by decide +kernel

end ConductorDescent.NineMotion.Capacity
