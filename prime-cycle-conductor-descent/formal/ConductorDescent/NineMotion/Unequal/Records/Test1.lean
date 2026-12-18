module

public import ConductorDescent.NineMotion.Unequal.Records.Screen
public import ConductorDescent.NineMotion.Unequal.Page1

/-!
# Checking large-product page 1
-/

public section

namespace ConductorDescent.NineMotion.Unequal

theorem page1_checked : checked page1 125291 288 30976 208895 = true := by decide +kernel

end ConductorDescent.NineMotion.Unequal
