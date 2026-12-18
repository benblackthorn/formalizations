module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 29
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem scan29 : run 29 (screen.check 29) (initials 29) = true := by decide +kernel

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
