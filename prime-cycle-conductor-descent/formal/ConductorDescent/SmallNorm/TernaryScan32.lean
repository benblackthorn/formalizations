module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 32
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan32Part0 :
    run 32 (screen.check 32)
      [(2, 3), (2, 5), (2, 6)] = true := by decide +kernel

private theorem scan32Part1 :
    run 32 (screen.check 32)
      [(3, 4), (3, 5)] = true := by decide +kernel

private theorem scan32Part2 :
    run 32 (screen.check 32)
      [(3, 6)] = true := by decide +kernel

private theorem scan32Part3 :
    run 32 (screen.check 32)
      [(5, 6), (5, 7)] = true := by decide +kernel

private theorem scan32Part4 :
    run 32 (screen.check 32)
      [(5, 8)] = true := by decide +kernel

private theorem scan32Part5 :
    run 32 (screen.check 32)
      [(6, 8)] = true := by decide +kernel

theorem scan32 : run 32 (screen.check 32) (initials 32) = true := by
  have h := (run_append scan32Part0
    (run_append scan32Part1
    (run_append scan32Part2
    (run_append scan32Part3
    (run_append scan32Part4
    scan32Part5)))))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
