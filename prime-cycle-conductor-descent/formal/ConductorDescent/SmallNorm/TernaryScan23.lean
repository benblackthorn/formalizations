module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 23
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan23Part0 :
    run 23 (screen.check 23)
      [(2, 3), (3, 4)] = true := by decide +kernel

private theorem scan23Part1Step0 :
    part 23 (screen.check 23) 3 5 [2, 4, 6] = true := by decide +kernel

private theorem scan23Part1Step1 :
    part 23 (screen.check 23) 3 5 [7] = true := by decide +kernel

private theorem scan23Part1 : run 23 (screen.check 23) [(3, 5)] = true := by
  have h := (part_append scan23Part1Step0
    scan23Part1Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

theorem scan23 : run 23 (screen.check 23) (initials 23) = true := by
  have h := (run_append scan23Part0
    scan23Part1)
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
