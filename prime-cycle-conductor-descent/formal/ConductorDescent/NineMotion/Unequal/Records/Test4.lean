module

public import ConductorDescent.NineMotion.Unequal.Records.Screen
public import ConductorDescent.NineMotion.Unequal.Page4

/-!
# Checking large-product page 4
-/

public section

namespace ConductorDescent.NineMotion.Unequal

theorem page4_checked : checked page4 122554 155 33561600 120586239 = true := by decide +kernel

end ConductorDescent.NineMotion.Unequal
