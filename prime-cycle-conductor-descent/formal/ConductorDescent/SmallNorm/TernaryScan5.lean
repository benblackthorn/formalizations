module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 5
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan5Part0 :
    run 5 (screen.check 5)
      [(2, 3), (2, 5), (3, 4)] = true := by decide +kernel

private theorem scan5Part1Step0 :
    part 5 (screen.check 5) 3 5 [2, 4, 6, 7, 8, 9] = true := by decide +kernel

private theorem scan5Part1Step1 :
    part 5 (screen.check 5) 3 5 [10] = true := by decide +kernel

private theorem scan5Part1 : run 5 (screen.check 5) [(3, 5)] = true := by
  have h := (part_append scan5Part1Step0
    scan5Part1Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan5Part2 :
    run 5 (screen.check 5)
      [(5, 6)] = true := by decide +kernel

private theorem scan5Part3 :
    run 5 (screen.check 5)
      [(5, 7), (5, 8)] = true := by decide +kernel

private theorem scan5Part4 :
    run 5 (screen.check 5)
      [(5, 9)] = true := by decide +kernel

private theorem scan5Part5 :
    run 5 (screen.check 5)
      [(5, 10)] = true := by decide +kernel

theorem scan5 : run 5 (screen.check 5) (initials 5) = true := by
  have h := (run_append scan5Part0
    (run_append scan5Part1
    (run_append scan5Part2
    (run_append scan5Part3
    (run_append scan5Part4
    scan5Part5)))))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
