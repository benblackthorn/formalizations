module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 21
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan21Part0 :
    run 21 (screen.check 21)
      [(2, 3), (2, 4), (2, 5)] = true := by decide +kernel

private theorem scan21Part1 :
    run 21 (screen.check 21)
      [(2, 6), (2, 7)] = true := by decide +kernel

private theorem scan21Part2Step0 :
    part 21 (screen.check 21) 2 8 [3, 4, 5, 6, 7] = true := by decide +kernel

private theorem scan21Part2Step1 :
    part 21 (screen.check 21) 2 8 [9, 10] = true := by decide +kernel

private theorem scan21Part2 : run 21 (screen.check 21) [(2, 8)] = true := by
  have h := (part_append scan21Part2Step0
    scan21Part2Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan21Part3 :
    run 21 (screen.check 21)
      [(4, 2), (4, 3), (4, 6)] = true := by decide +kernel

private theorem scan21Part4 :
    run 21 (screen.check 21)
      [(4, 7)] = true := by decide +kernel

private theorem scan21Part5Step0 :
    part 21 (screen.check 21) 4 8 [2, 3, 5, 6, 7] = true := by decide +kernel

private theorem scan21Part5Step1 :
    part 21 (screen.check 21) 4 8 [9, 10] = true := by decide +kernel

private theorem scan21Part5 : run 21 (screen.check 21) [(4, 8)] = true := by
  have h := (part_append scan21Part5Step0
    scan21Part5Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan21Part6 :
    run 21 (screen.check 21)
      [(6, 7)] = true := by decide +kernel

private theorem scan21Part7Step0 :
    part 21 (screen.check 21) 6 8 [2, 3, 4, 5, 7] = true := by decide +kernel

private theorem scan21Part7Step1 :
    part 21 (screen.check 21) 6 8 [9, 10] = true := by decide +kernel

private theorem scan21Part7 : run 21 (screen.check 21) [(6, 8)] = true := by
  have h := (part_append scan21Part7Step0
    scan21Part7Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan21Part8 :
    run 21 (screen.check 21)
      [(8, 9)] = true := by decide +kernel

private theorem scan21Part9 :
    run 21 (screen.check 21)
      [(8, 10)] = true := by decide +kernel

theorem scan21 : run 21 (screen.check 21) (initials 21) = true := by
  have h := (run_append scan21Part0
    (run_append scan21Part1
    (run_append scan21Part2
    (run_append scan21Part3
    (run_append scan21Part4
    (run_append scan21Part5
    (run_append scan21Part6
    (run_append scan21Part7
    (run_append scan21Part8
    scan21Part9)))))))))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
