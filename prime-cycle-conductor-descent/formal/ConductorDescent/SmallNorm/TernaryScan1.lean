module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 1
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem scan1 : run 1 (screen.check 1) (initials 1) = true := by decide +kernel

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
