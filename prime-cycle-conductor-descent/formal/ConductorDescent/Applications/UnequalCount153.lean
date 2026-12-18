module

public import ConductorDescent.Applications.UnequalAccounting

/-!
# Counts on anchors 153 to 175

Each block checks the exact number of free coordinates.
-/

public section

namespace ConductorDescent.Unequal

theorem count_153 : Budget 153 23 217 :=
  Budget.piece (a := 153) (w := 6) (d := 9) (n := 28)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 159) (w := 6) (d := 9) (n := 58)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 165) (w := 6) (d := 9) (n := 90)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 171) (w := 5) (d := 9) (n := 41)
      (by decide +kernel) (by decide))

end ConductorDescent.Unequal
