module

public import ConductorDescent.NineMotion.Capacity.Rows

/-!
# Testing the small-factor masks from 48 through 95

Each test takes every nonzero dilation of the given masks.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

theorem masks_48 : test 48 4 = 0 := by decide +kernel

theorem masks_52 : test 52 4 = 0 := by decide +kernel

theorem masks_56 : test 56 4 = 0 := by decide +kernel

theorem masks_60 : test 60 4 = 0 := by decide +kernel

theorem masks_64 : test 64 4 = 0 := by decide +kernel

theorem masks_68 : test 68 4 = 0 := by decide +kernel

theorem masks_72 : test 72 4 = 0 := by decide +kernel

theorem masks_76 : test 76 4 = 0 := by decide +kernel

theorem masks_80 : test 80 4 = 0 := by decide +kernel

theorem masks_84 : test 84 4 = 0 := by decide +kernel

theorem masks_88 : test 88 4 = 0 := by decide +kernel

theorem masks_92 : test 92 4 = 0 := by decide +kernel

end ConductorDescent.NineMotion.Capacity
