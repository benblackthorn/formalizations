module

public import ConductorDescent.Applications.UnequalAccounting

/-!
# Counts on anchors 105 to 128

Each block checks the exact number of free coordinates.
-/

public section

namespace ConductorDescent.Unequal

theorem count_105 : Budget 105 24 462 :=
  Budget.piece (a := 105) (w := 6) (d := 9) (n := 122)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 111) (w := 6) (d := 9) (n := 94)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 117) (w := 6) (d := 9) (n := 138)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 123) (w := 6) (d := 9) (n := 108)
      (by decide +kernel) (by decide))

end ConductorDescent.Unequal
