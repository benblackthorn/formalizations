module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 31
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem scan31 : run 31 (screen.check 31) (initials 31) = true := by decide +kernel

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
