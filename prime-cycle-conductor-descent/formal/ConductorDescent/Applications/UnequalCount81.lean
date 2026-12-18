module

public import ConductorDescent.Applications.UnequalAccounting

/-!
# Counts on anchors 81 to 104

Each block checks the exact number of free coordinates.
-/

public section

namespace ConductorDescent.Unequal

theorem count_81 : Budget 81 24 246 :=
  Budget.piece (a := 81) (w := 6) (d := 9) (n := 90)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 87) (w := 6) (d := 9) (n := 60)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 93) (w := 6) (d := 9) (n := 60)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 99) (w := 6) (d := 9) (n := 36)
      (by decide +kernel) (by decide))

end ConductorDescent.Unequal
