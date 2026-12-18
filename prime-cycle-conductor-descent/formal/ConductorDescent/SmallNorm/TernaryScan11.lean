module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 11
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan11Part0 :
    run 11 (screen.check 11)
      [(2, 3), (2, 4), (2, 6)] = true := by decide +kernel

private theorem scan11Part1 :
    run 11 (screen.check 11)
      [(2, 8), (2, 9), (2, 10), (8, 9)] = true := by decide +kernel

private theorem scan11Part2 :
    run 11 (screen.check 11)
      [(8, 10)] = true := by decide +kernel

theorem scan11 : run 11 (screen.check 11) (initials 11) = true := by
  have h := (run_append scan11Part0
    (run_append scan11Part1
    scan11Part2))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
