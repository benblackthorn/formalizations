module

public import ConductorDescent.NineMotion.Unequal.Records.Screen
public import ConductorDescent.NineMotion.Unequal.Page3

/-!
# Checking large-product page 3
-/

public section

namespace ConductorDescent.NineMotion.Unequal

theorem page3_checked : checked page3 120441 180 4458625 33561599 = true := by decide +kernel

end ConductorDescent.NineMotion.Unequal
