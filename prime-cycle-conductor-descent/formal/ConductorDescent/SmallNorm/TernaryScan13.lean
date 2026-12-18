module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 13
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan13Part0 :
    run 13 (screen.check 13)
      [(2, 3), (2, 4)] = true := by decide +kernel

private theorem scan13Part1Step0 :
    part 13 (screen.check 13) 2 5 [3, 4, 6, 7, 8, 9] = true := by decide +kernel

private theorem scan13Part1Step1 :
    part 13 (screen.check 13) 2 5 [10] = true := by decide +kernel

private theorem scan13Part1 : run 13 (screen.check 13) [(2, 5)] = true := by
  have h := (part_append scan13Part1Step0
    scan13Part1Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan13Part2 :
    run 13 (screen.check 13)
      [(5, 6), (5, 7), (5, 8), (5, 9)] = true := by decide +kernel

private theorem scan13Part3 :
    run 13 (screen.check 13)
      [(5, 10)] = true := by decide +kernel

theorem scan13 : run 13 (screen.check 13) (initials 13) = true := by
  have h := (run_append scan13Part0
    (run_append scan13Part1
    (run_append scan13Part2
    scan13Part3)))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
