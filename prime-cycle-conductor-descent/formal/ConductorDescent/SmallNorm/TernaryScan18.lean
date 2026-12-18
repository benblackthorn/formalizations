module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 18
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan18Part0 :
    run 18 (screen.check 18)
      [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 3)] = true := by decide +kernel

private theorem scan18Part1 :
    run 18 (screen.check 18)
      [(4, 5), (5, 6), (5, 7)] = true := by decide +kernel

private theorem scan18Part2 :
    run 18 (screen.check 18)
      [(5, 9)] = true := by decide +kernel

theorem scan18 : run 18 (screen.check 18) (initials 18) = true := by
  have h := (run_append scan18Part0
    (run_append scan18Part1
    scan18Part2))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
