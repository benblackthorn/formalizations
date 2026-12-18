module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 22
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan22Part0Step0 :
    part 22 (screen.check 22) 2 3 [4, 5, 6] = true := by decide +kernel

private theorem scan22Part0Step1 :
    part 22 (screen.check 22) 2 3 [7] = true := by decide +kernel

private theorem scan22Part0 : run 22 (screen.check 22) [(2, 3)] = true := by
  have h := (part_append scan22Part0Step0
    scan22Part0Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan22Part1Step0 :
    part 22 (screen.check 22) 2 4 [3, 5, 6] = true := by decide +kernel

private theorem scan22Part1Step1 :
    part 22 (screen.check 22) 2 4 [7] = true := by decide +kernel

private theorem scan22Part1 : run 22 (screen.check 22) [(2, 4)] = true := by
  have h := (part_append scan22Part1Step0
    scan22Part1Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan22Part2Step0 :
    part 22 (screen.check 22) 2 5 [3, 4, 6] = true := by decide +kernel

private theorem scan22Part2Step1 :
    part 22 (screen.check 22) 2 5 [7, 8, 9, 10] = true := by decide +kernel

private theorem scan22Part2 : run 22 (screen.check 22) [(2, 5)] = true := by
  have h := (part_append scan22Part2Step0
    scan22Part2Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan22Part3Step0 :
    part 22 (screen.check 22) 2 6 [3, 4] = true := by decide +kernel

private theorem scan22Part3Step1 :
    part 22 (screen.check 22) 2 6 [5, 7, 8] = true := by decide +kernel

private theorem scan22Part3Step2 :
    part 22 (screen.check 22) 2 6 [9, 10] = true := by decide +kernel

private theorem scan22Part3 : run 22 (screen.check 22) [(2, 6)] = true := by
  have h := (part_append scan22Part3Step0
    (part_append scan22Part3Step1
    scan22Part3Step2))
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan22Part4Step0 :
    part 22 (screen.check 22) 2 7 [3, 4] = true := by decide +kernel

private theorem scan22Part4Step1 :
    part 22 (screen.check 22) 2 7 [5, 6] = true := by decide +kernel

private theorem scan22Part4Step2 :
    part 22 (screen.check 22) 2 7 [8, 9] = true := by decide +kernel

private theorem scan22Part4Step3 :
    part 22 (screen.check 22) 2 7 [10] = true := by decide +kernel

private theorem scan22Part4 : run 22 (screen.check 22) [(2, 7)] = true := by
  have h := (part_append scan22Part4Step0
    (part_append scan22Part4Step1
    (part_append scan22Part4Step2
    scan22Part4Step3)))
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan22Part5 :
    run 22 (screen.check 22)
      [(3, 4)] = true := by decide +kernel

private theorem scan22Part6Step0 :
    part 22 (screen.check 22) 3 6 [2, 4] = true := by decide +kernel

private theorem scan22Part6Step1 :
    part 22 (screen.check 22) 3 6 [5, 7] = true := by decide +kernel

private theorem scan22Part6Step2 :
    part 22 (screen.check 22) 3 6 [8, 9] = true := by decide +kernel

private theorem scan22Part6Step3 :
    part 22 (screen.check 22) 3 6 [10] = true := by decide +kernel

private theorem scan22Part6 : run 22 (screen.check 22) [(3, 6)] = true := by
  have h := (part_append scan22Part6Step0
    (part_append scan22Part6Step1
    (part_append scan22Part6Step2
    scan22Part6Step3)))
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan22Part7Step0 :
    part 22 (screen.check 22) 3 7 [2, 4, 5] = true := by decide +kernel

private theorem scan22Part7Step1 :
    part 22 (screen.check 22) 3 7 [6, 8, 9, 10] = true := by decide +kernel

private theorem scan22Part7 : run 22 (screen.check 22) [(3, 7)] = true := by
  have h := (part_append scan22Part7Step0
    scan22Part7Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan22Part8 :
    run 22 (screen.check 22)
      [(4, 3)] = true := by decide +kernel

private theorem scan22Part9Step0 :
    part 22 (screen.check 22) 4 6 [2, 3, 5, 7] = true := by decide +kernel

private theorem scan22Part9Step1 :
    part 22 (screen.check 22) 4 6 [8, 9, 10] = true := by decide +kernel

private theorem scan22Part9 : run 22 (screen.check 22) [(4, 6)] = true := by
  have h := (part_append scan22Part9Step0
    scan22Part9Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

theorem scan22 : run 22 (screen.check 22) (initials 22) = true := by
  have h := (run_append scan22Part0
    (run_append scan22Part1
    (run_append scan22Part2
    (run_append scan22Part3
    (run_append scan22Part4
    (run_append scan22Part5
    (run_append scan22Part6
    (run_append scan22Part7
    (run_append scan22Part8
    scan22Part9)))))))))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
