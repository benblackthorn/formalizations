module

public import ConductorDescent.SmallNorm.TernarySubdivision

/-!
# Checking the readings of template 8
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

private theorem scan8Part0 :
    run 8 (screen.check 8)
      [(2, 3)] = true := by decide +kernel

private theorem scan8Part1 :
    run 8 (screen.check 8)
      [(2, 7), (2, 9)] = true := by decide +kernel

private theorem scan8Part2Step0 :
    part 8 (screen.check 8) 3 4 [2, 5, 7, 8, 9] = true := by decide +kernel

private theorem scan8Part2Step1 :
    part 8 (screen.check 8) 3 4 [10] = true := by decide +kernel

private theorem scan8Part2 : run 8 (screen.check 8) [(3, 4)] = true := by
  have h := (part_append scan8Part2Step0
    scan8Part2Step1)
  exact run_single (part_of_eq (by decide +kernel) h)

private theorem scan8Part3 :
    run 8 (screen.check 8)
      [(3, 5)] = true := by decide +kernel

private theorem scan8Part4 :
    run 8 (screen.check 8)
      [(3, 7)] = true := by decide +kernel

private theorem scan8Part5 :
    run 8 (screen.check 8)
      [(3, 8)] = true := by decide +kernel

private theorem scan8Part6 :
    run 8 (screen.check 8)
      [(3, 9)] = true := by decide +kernel

private theorem scan8Part7 :
    run 8 (screen.check 8)
      [(3, 10)] = true := by decide +kernel

private theorem scan8Part8 :
    run 8 (screen.check 8)
      [(7, 8), (7, 9)] = true := by decide +kernel

private theorem scan8Part9 :
    run 8 (screen.check 8)
      [(7, 10), (9, 7), (9, 8)] = true := by decide +kernel

theorem scan8 : run 8 (screen.check 8) (initials 8) = true := by
  have h := (run_append scan8Part0
    (run_append scan8Part1
    (run_append scan8Part2
    (run_append scan8Part3
    (run_append scan8Part4
    (run_append scan8Part5
    (run_append scan8Part6
    (run_append scan8Part7
    (run_append scan8Part8
    scan8Part9)))))))))
  exact run_of_eq (by decide +kernel) h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
