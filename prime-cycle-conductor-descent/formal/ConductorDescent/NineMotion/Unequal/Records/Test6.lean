module

public import ConductorDescent.NineMotion.Unequal.Records.Screen
public import ConductorDescent.NineMotion.Unequal.Page6

/-!
# Checking large-product page 6
-/

public section

namespace ConductorDescent.NineMotion.Unequal

theorem page6_checked : checked page6 103994 48 335544331 536870911 = true := by decide +kernel

end ConductorDescent.NineMotion.Unequal
