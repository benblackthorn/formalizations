module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 4
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan4Part0 :
    run 4 (screen.check 4)
      [(2, 3), (2, 5), (3, 4)] = true := by decide +kernel

private theorem scan4Part1 :
    run 4 (screen.check 4)
      [(3, 5), (5, 6)] = true := by decide +kernel

private theorem scan4Part2 :
    run 4 (screen.check 4)
      [(5, 7), (5, 8)] = true := by decide +kernel

theorem scan4 : run 4 (screen.check 4) (initials 4) = true := by
  have h := (run_append scan4Part0
    (run_append scan4Part1
    scan4Part2))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
