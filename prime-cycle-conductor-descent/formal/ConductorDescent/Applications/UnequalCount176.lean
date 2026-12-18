module

public import ConductorDescent.Applications.UnequalAccounting

/-!
# Counts on anchors 176 to 179

Each block checks the exact number of free coordinates.
-/

public section

namespace ConductorDescent.Unequal

theorem count_176 : Budget 176 4 69432 :=
  Budget.piece (a := 176) (w := 1) (d := 11) (n := 17358)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 177) (w := 1) (d := 11) (n := 17358)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 178) (w := 1) (d := 11) (n := 17358)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 179) (w := 1) (d := 11) (n := 17358)
      (by decide +kernel) (by decide))

end ConductorDescent.Unequal
