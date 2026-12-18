module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 28
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan28Part0 :
    run 28 (screen.check 28)
      [(2, 3)] = true := by decide +kernel

private theorem scan28Part1Step0 :
    part 28 (screen.check 28) 2 6 [3] = true := by decide +kernel

private theorem scan28Part1Step1 :
    part 28 (screen.check 28) 2 6 [7] = true := by decide +kernel

private theorem scan28Part1 : run 28 (screen.check 28) [(2, 6)] = true := by
  have h := (part_append scan28Part1Step0
    scan28Part1Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan28Part2Step0 :
    part 28 (screen.check 28) 6 7 [2] = true := by decide +kernel

private theorem scan28Part2Step1 :
    part 28 (screen.check 28) 6 7 [8] = true := by decide +kernel

private theorem scan28Part2 : run 28 (screen.check 28) [(6, 7)] = true := by
  have h := (part_append scan28Part2Step0
    scan28Part2Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

theorem scan28 : run 28 (screen.check 28) (initials 28) = true := by
  have h := (run_append scan28Part0
    (run_append scan28Part1
    scan28Part2))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
