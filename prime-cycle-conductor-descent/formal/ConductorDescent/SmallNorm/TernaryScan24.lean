module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 24
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan24Part0 :
    run 24 (screen.check 24)
      [(2, 3), (2, 4), (3, 4)] = true := by decide +kernel

private theorem scan24Part1 :
    run 24 (screen.check 24)
      [(3, 5)] = true := by decide +kernel

private theorem scan24Part2 :
    run 24 (screen.check 24)
      [(3, 6), (4, 3)] = true := by decide +kernel

private theorem scan24Part3 :
    run 24 (screen.check 24)
      [(4, 5)] = true := by decide +kernel

theorem scan24 : run 24 (screen.check 24) (initials 24) = true := by
  have h := (run_append scan24Part0
    (run_append scan24Part1
    (run_append scan24Part2
    scan24Part3)))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
