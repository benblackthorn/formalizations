module

public import ConductorDescent.NineMotion.Unequal.Records.Screen
public import ConductorDescent.NineMotion.Unequal.Page5

/-!
# Checking large-product page 5
-/

public section

namespace ConductorDescent.NineMotion.Unequal

theorem page5_checked : checked page5 117775 405 120586240 335544330 = true := by decide +kernel

end ConductorDescent.NineMotion.Unequal
