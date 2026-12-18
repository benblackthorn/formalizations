module

public import ConductorDescent.NineMotion.Unequal.Records.Screen
public import ConductorDescent.NineMotion.Unequal.Page2

/-!
# Checking large-product page 2
-/

public section

namespace ConductorDescent.NineMotion.Unequal

theorem page2_checked : checked page2 122111 206 208896 4458624 = true := by decide +kernel

end ConductorDescent.NineMotion.Unequal
