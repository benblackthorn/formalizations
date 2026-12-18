module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 3
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan3Part0 :
    run 3 (screen.check 3)
      [(2, 3), (2, 5), (3, 4), (3, 5), (5, 6)] = true := by decide +kernel

private theorem scan3Part1 :
    run 3 (screen.check 3)
      [(5, 7), (5, 9)] = true := by decide +kernel

theorem scan3 : run 3 (screen.check 3) (initials 3) = true := by
  have h := (run_append scan3Part0
    scan3Part1)
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
