module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 25
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan25Part0Step0 :
    part 25 (screen.check 25) 2 3 [4] = true := by decide +kernel

private theorem scan25Part0Step1 :
    part 25 (screen.check 25) 2 3 [6] = true := by decide +kernel

private theorem scan25Part0 : run 25 (screen.check 25) [(2, 3)] = true := by
  have h := (part_append scan25Part0Step0
    scan25Part0Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan25Part1Step0 :
    part 25 (screen.check 25) 2 6 [3] = true := by decide +kernel

private theorem scan25Part1Step1 :
    part 25 (screen.check 25) 2 6 [7] = true := by decide +kernel

private theorem scan25Part1 : run 25 (screen.check 25) [(2, 6)] = true := by
  have h := (part_append scan25Part1Step0
    scan25Part1Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan25Part2Step0 :
    part 25 (screen.check 25) 6 2 [3] = true := by decide +kernel

private theorem scan25Part2Step1 :
    part 25 (screen.check 25) 6 2 [7] = true := by decide +kernel

private theorem scan25Part2 : run 25 (screen.check 25) [(6, 2)] = true := by
  have h := (part_append scan25Part2Step0
    scan25Part2Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan25Part3Step0 :
    part 25 (screen.check 25) 6 7 [2] = true := by decide +kernel

private theorem scan25Part3Step1 :
    part 25 (screen.check 25) 6 7 [8] = true := by decide +kernel

private theorem scan25Part3 : run 25 (screen.check 25) [(6, 7)] = true := by
  have h := (part_append scan25Part3Step0
    scan25Part3Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

theorem scan25 : run 25 (screen.check 25) (initials 25) = true := by
  have h := (run_append scan25Part0
    (run_append scan25Part1
    (run_append scan25Part2
    scan25Part3)))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
