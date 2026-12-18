module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 16
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan16Part0 :
    run 16 (screen.check 16)
      [(2, 3), (2, 4), (2, 6), (2, 7)] = true := by decide +kernel

private theorem scan16Part1 :
    run 16 (screen.check 16)
      [(2, 8), (6, 7), (6, 8)] = true := by decide +kernel

private theorem scan16Part2 :
    run 16 (screen.check 16)
      [(8, 9), (8, 10)] = true := by decide +kernel

theorem scan16 : run 16 (screen.check 16) (initials 16) = true := by
  have h := (run_append scan16Part0
    (run_append scan16Part1
    scan16Part2))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
