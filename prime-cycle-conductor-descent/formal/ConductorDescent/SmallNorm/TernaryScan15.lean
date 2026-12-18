module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 15
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem scan15 : run 15 (screen.check 15) (initials 15) = true := by decide +kernel

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
