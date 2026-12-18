module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 26
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem scan26 : run 26 (screen.check 26) (initials 26) = true := by decide +kernel

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
