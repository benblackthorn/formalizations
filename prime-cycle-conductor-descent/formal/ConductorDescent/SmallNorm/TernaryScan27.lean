module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 27
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan27Part0 :
    run 27 (screen.check 27)
      [(2, 3), (2, 4), (3, 4)] = true := by decide +kernel

private theorem scan27Part1 :
    run 27 (screen.check 27)
      [(3, 5)] = true := by decide +kernel

private theorem scan27Part2 :
    run 27 (screen.check 27)
      [(3, 6)] = true := by decide +kernel

private theorem scan27Part3 :
    run 27 (screen.check 27)
      [(4, 6)] = true := by decide +kernel

theorem scan27 : run 27 (screen.check 27) (initials 27) = true := by
  have h := (run_append scan27Part0
    (run_append scan27Part1
    (run_append scan27Part2
    scan27Part3)))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
