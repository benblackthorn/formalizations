module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 7
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan7Part0 :
    run 7 (screen.check 7)
      [(2, 3), (2, 4), (2, 6), (2, 7)] = true := by decide +kernel

private theorem scan7Part1 :
    run 7 (screen.check 7)
      [(2, 8), (6, 2), (6, 4)] = true := by decide +kernel

private theorem scan7Part2 :
    run 7 (screen.check 7)
      [(6, 7), (6, 8), (8, 2)] = true := by decide +kernel

private theorem scan7Part3 :
    run 7 (screen.check 7)
      [(8, 6), (8, 9), (8, 10)] = true := by decide +kernel

theorem scan7 : run 7 (screen.check 7) (initials 7) = true := by
  have h := (run_append scan7Part0
    (run_append scan7Part1
    (run_append scan7Part2
    scan7Part3)))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
