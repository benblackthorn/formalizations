module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 6
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan6Part0 :
    run 6 (screen.check 6)
      [(2, 3), (2, 4), (2, 6), (2, 7)] = true := by decide +kernel

private theorem scan6Part1 :
    run 6 (screen.check 6)
      [(2, 9), (6, 7), (7, 8), (7, 9)] = true := by decide +kernel

theorem scan6 : run 6 (screen.check 6) (initials 6) = true := by
  have h := (run_append scan6Part0
    scan6Part1)
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
