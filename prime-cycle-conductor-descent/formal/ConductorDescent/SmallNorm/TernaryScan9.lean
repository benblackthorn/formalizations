module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 9
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem scan9 : run 9 (screen.check 9) (initials 9) = true := by decide +kernel

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
