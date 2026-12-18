module

public import ConductorDescent.Applications.UnequalAccounting

/-!
# Counts on anchors 57 to 80

Each block checks the exact number of free coordinates.
-/

public section

namespace ConductorDescent.Unequal

theorem count_57 : Budget 57 24 578 :=
  Budget.piece (a := 57) (w := 6) (d := 9) (n := 115)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 63) (w := 6) (d := 9) (n := 170)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 69) (w := 6) (d := 9) (n := 221)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 75) (w := 6) (d := 9) (n := 72)
      (by decide +kernel) (by decide))

end ConductorDescent.Unequal
