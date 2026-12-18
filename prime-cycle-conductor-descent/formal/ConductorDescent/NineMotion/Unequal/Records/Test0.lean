module

public import ConductorDescent.NineMotion.Unequal.Records.Screen
public import ConductorDescent.NineMotion.Unequal.Page0

/-!
# Checking large-product page 0
-/

public section

namespace ConductorDescent.NineMotion.Unequal

theorem page0_checked : checked page0 124377 99 0 30975 = true := by decide +kernel

end ConductorDescent.NineMotion.Unequal
