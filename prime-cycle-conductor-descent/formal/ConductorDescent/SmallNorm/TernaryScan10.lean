module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 10
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem scan10 : run 10 (screen.check 10) (initials 10) = true := by decide +kernel

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
