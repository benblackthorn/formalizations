module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 19
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan19Part0 :
    run 19 (screen.check 19)
      [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5)] = true := by decide +kernel

private theorem scan19Part1 :
    run 19 (screen.check 19)
      [(4, 3), (4, 5), (5, 6), (5, 7)] = true := by decide +kernel

private theorem scan19Part2 :
    run 19 (screen.check 19)
      [(5, 8)] = true := by decide +kernel

theorem scan19 : run 19 (screen.check 19) (initials 19) = true := by
  have h := (run_append scan19Part0
    (run_append scan19Part1
    scan19Part2))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
