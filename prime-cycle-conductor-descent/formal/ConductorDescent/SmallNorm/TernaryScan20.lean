module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 20
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan20Part0 :
    run 20 (screen.check 20)
      [(2, 3), (2, 4)] = true := by decide +kernel

private theorem scan20Part1Step0 :
    part 20 (screen.check 20) 2 5 [3, 4, 6, 7, 8] = true := by decide +kernel

private theorem scan20Part1Step1 :
    part 20 (screen.check 20) 2 5 [9, 10] = true := by decide +kernel

private theorem scan20Part1 : run 20 (screen.check 20) [(2, 5)] = true := by
  have h := (part_append scan20Part1Step0
    scan20Part1Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan20Part2 :
    run 20 (screen.check 20)
      [(3, 4)] = true := by decide +kernel

private theorem scan20Part3Step0 :
    part 20 (screen.check 20) 3 5 [2, 4, 6, 7, 8] = true := by decide +kernel

private theorem scan20Part3Step1 :
    part 20 (screen.check 20) 3 5 [9, 10] = true := by decide +kernel

private theorem scan20Part3 : run 20 (screen.check 20) [(3, 5)] = true := by
  have h := (part_append scan20Part3Step0
    scan20Part3Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan20Part4 :
    run 20 (screen.check 20)
      [(4, 3)] = true := by decide +kernel

private theorem scan20Part5Step0 :
    part 20 (screen.check 20) 4 5 [2, 3, 6, 7, 8] = true := by decide +kernel

private theorem scan20Part5Step1 :
    part 20 (screen.check 20) 4 5 [9, 10] = true := by decide +kernel

private theorem scan20Part5 : run 20 (screen.check 20) [(4, 5)] = true := by
  have h := (part_append scan20Part5Step0
    scan20Part5Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan20Part6 :
    run 20 (screen.check 20)
      [(5, 6)] = true := by decide +kernel

private theorem scan20Part7 :
    run 20 (screen.check 20)
      [(5, 7)] = true := by decide +kernel

private theorem scan20Part8 :
    run 20 (screen.check 20)
      [(5, 8)] = true := by decide +kernel

private theorem scan20Part9 :
    run 20 (screen.check 20)
      [(5, 9)] = true := by decide +kernel

private theorem scan20Part10 :
    run 20 (screen.check 20)
      [(5, 10)] = true := by decide +kernel

theorem scan20 : run 20 (screen.check 20) (initials 20) = true := by
  have h := (run_append scan20Part0
    (run_append scan20Part1
    (run_append scan20Part2
    (run_append scan20Part3
    (run_append scan20Part4
    (run_append scan20Part5
    (run_append scan20Part6
    (run_append scan20Part7
    (run_append scan20Part8
    (run_append scan20Part9
    scan20Part10))))))))))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
