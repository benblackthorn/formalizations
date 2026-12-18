module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 33
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan33Part0 :
    run 33 (screen.check 33)
      [(2, 3), (2, 4)] = true := by decide +kernel

private theorem scan33Part1 :
    run 33 (screen.check 33)
      [(2, 5), (2, 10), (3, 2)] = true := by decide +kernel

private theorem scan33Part2 :
    run 33 (screen.check 33)
      [(3, 4), (3, 10)] = true := by decide +kernel

theorem scan33 : run 33 (screen.check 33) (initials 33) = true := by
  have h := (run_append scan33Part0
    (run_append scan33Part1
    scan33Part2))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
