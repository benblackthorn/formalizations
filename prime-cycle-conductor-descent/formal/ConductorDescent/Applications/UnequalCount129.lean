module

public import ConductorDescent.Applications.UnequalAccounting

/-!
# Counts on anchors 129 to 152

Each block checks the exact number of free coordinates.
-/

public section

namespace ConductorDescent.Unequal

theorem count_129 : Budget 129 24 425 :=
  Budget.piece (a := 129) (w := 6) (d := 9) (n := 56)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 135) (w := 6) (d := 9) (n := 93)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 141) (w := 6) (d := 9) (n := 176)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 147) (w := 6) (d := 9) (n := 100)
      (by decide +kernel) (by decide))

end ConductorDescent.Unequal
