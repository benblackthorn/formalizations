module

public import ConductorDescent.NineMotion.Capacity.Rows

/-!
# Testing the small-factor masks from 144 through 182

Each test takes every nonzero dilation of the given masks.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

theorem masks_144 : test 144 4 = 0 := by decide +kernel

theorem masks_148 : test 148 4 = 0 := by decide +kernel

theorem masks_152 : test 152 4 = 0 := by decide +kernel

theorem masks_156 : test 156 4 = 0 := by decide +kernel

theorem masks_160 : test 160 4 = 0 := by decide +kernel

theorem masks_164 : test 164 4 = 0 := by decide +kernel

theorem masks_168 : test 168 4 = 0 := by decide +kernel

theorem masks_172 : test 172 4 = 0 := by decide +kernel

theorem masks_176 : test 176 4 = 0 := by decide +kernel

theorem masks_180 : test 180 3 = 0 := by decide +kernel

end ConductorDescent.NineMotion.Capacity
