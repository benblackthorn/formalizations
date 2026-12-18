module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 14
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan14Part0 :
    run 14 (screen.check 14)
      [(2, 3), (2, 4)] = true := by decide +kernel

private theorem scan14Part1 :
    run 14 (screen.check 14)
      [(2, 5)] = true := by decide +kernel

private theorem scan14Part2 :
    run 14 (screen.check 14)
      [(2, 6)] = true := by decide +kernel

private theorem scan14Part3 :
    run 14 (screen.check 14)
      [(2, 7)] = true := by decide +kernel

theorem scan14 : run 14 (screen.check 14) (initials 14) = true := by
  have h := (run_append scan14Part0
    (run_append scan14Part1
    (run_append scan14Part2
    scan14Part3)))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
