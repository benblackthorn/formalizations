module

public import ConductorDescent.Applications.UnequalAccounting

/-!
# Counts on anchors 33 to 56

Each block checks the exact number of free coordinates.
-/

public section

namespace ConductorDescent.Unequal

theorem count_33 : Budget 33 24 566 :=
  Budget.piece (a := 33) (w := 6) (d := 9) (n := 224)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 39) (w := 6) (d := 9) (n := 144)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 45) (w := 6) (d := 9) (n := 103)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 51) (w := 6) (d := 9) (n := 95)
      (by decide +kernel) (by decide))

end ConductorDescent.Unequal
