module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 2
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem scan2 : run 2 (screen.check 2) (initials 2) = true := by decide +kernel

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
