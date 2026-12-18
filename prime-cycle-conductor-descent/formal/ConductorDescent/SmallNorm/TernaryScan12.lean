module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 12
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem scan12 : run 12 (screen.check 12) (initials 12) = true := by decide +kernel

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
