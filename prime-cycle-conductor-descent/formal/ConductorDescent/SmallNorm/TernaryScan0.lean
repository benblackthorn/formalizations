module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 0
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem scan0 : run 0 (screen.check 0) (initials 0) = true := by decide +kernel

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
