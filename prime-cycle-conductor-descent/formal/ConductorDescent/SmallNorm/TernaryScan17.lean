module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 17
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan17Part0 :
    run 17 (screen.check 17)
      [(2, 3)] = true := by decide +kernel

private theorem scan17Part1Step0 :
    part 17 (screen.check 17) 2 4 [3, 5, 6, 7] = true := by decide +kernel

private theorem scan17Part1Step1 :
    part 17 (screen.check 17) 2 4 [8, 9, 10] = true := by decide +kernel

private theorem scan17Part1 : run 17 (screen.check 17) [(2, 4)] = true := by
  have h := (part_append scan17Part1Step0
    scan17Part1Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan17Part2 :
    run 17 (screen.check 17)
      [(2, 6)] = true := by decide +kernel

private theorem scan17Part3 :
    run 17 (screen.check 17)
      [(2, 7)] = true := by decide +kernel

private theorem scan17Part4Step0 :
    part 17 (screen.check 17) 2 8 [3, 4, 6, 7, 9] = true := by decide +kernel

private theorem scan17Part4Step1 :
    part 17 (screen.check 17) 2 8 [10] = true := by decide +kernel

private theorem scan17Part4 : run 17 (screen.check 17) [(2, 8)] = true := by
  have h := (part_append scan17Part4Step0
    scan17Part4Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan17Part5 :
    run 17 (screen.check 17)
      [(2, 9)] = true := by decide +kernel

private theorem scan17Part6 :
    run 17 (screen.check 17)
      [(2, 10)] = true := by decide +kernel

private theorem scan17Part7 :
    run 17 (screen.check 17)
      [(6, 7), (6, 9)] = true := by decide +kernel

private theorem scan17Part8 :
    run 17 (screen.check 17)
      [(7, 8), (7, 9)] = true := by decide +kernel

private theorem scan17Part9 :
    run 17 (screen.check 17)
      [(7, 10), (9, 10)] = true := by decide +kernel

theorem scan17 : run 17 (screen.check 17) (initials 17) = true := by
  have h := (run_append scan17Part0
    (run_append scan17Part1
    (run_append scan17Part2
    (run_append scan17Part3
    (run_append scan17Part4
    (run_append scan17Part5
    (run_append scan17Part6
    (run_append scan17Part7
    (run_append scan17Part8
    scan17Part9)))))))))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
