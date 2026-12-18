module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 30
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan30Part0 :
    run 30 (screen.check 30)
      [(2, 3), (2, 4), (3, 4)] = true := by decide +kernel

private theorem scan30Part1 :
    run 30 (screen.check 30)
      [(3, 5)] = true := by decide +kernel

private theorem scan30Part2 :
    run 30 (screen.check 30)
      [(3, 6), (4, 3), (4, 5)] = true := by decide +kernel

theorem scan30 : run 30 (screen.check 30) (initials 30) = true := by
  have h := (run_append scan30Part0
    (run_append scan30Part1
    scan30Part2))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
