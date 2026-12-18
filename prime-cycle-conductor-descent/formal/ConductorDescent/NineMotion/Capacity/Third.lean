module

public import ConductorDescent.NineMotion.Capacity.Rows

/-!
# Testing the small-factor masks from 96 through 143

Each test takes every nonzero dilation of the given masks.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

theorem masks_96 : test 96 4 = 0 := by decide +kernel

theorem masks_100 : test 100 4 = 0 := by decide +kernel

theorem masks_104 : test 104 4 = 0 := by decide +kernel

theorem masks_108 : test 108 4 = 0 := by decide +kernel

theorem masks_112 : test 112 4 = 0 := by decide +kernel

theorem masks_116 : test 116 4 = 0 := by decide +kernel

theorem masks_120 : test 120 4 = 0 := by decide +kernel

theorem masks_124 : test 124 4 = 0 := by decide +kernel

theorem masks_128 : test 128 4 = 0 := by decide +kernel

theorem masks_132 : test 132 4 = 0 := by decide +kernel

theorem masks_136 : test 136 4 = 0 := by decide +kernel

theorem masks_140 : test 140 4 = 0 := by decide +kernel

end ConductorDescent.NineMotion.Capacity
