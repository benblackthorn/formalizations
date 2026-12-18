module

public import ConductorDescent.Applications.UnequalAccounting

/-!
# Counts on anchors 180 to 182

Each block checks the exact number of free coordinates.
-/

public section

namespace ConductorDescent.Unequal

theorem count_180 : Budget 180 3 52074 :=
  Budget.piece (a := 180) (w := 1) (d := 11) (n := 17358)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 181) (w := 1) (d := 11) (n := 17358)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 182) (w := 1) (d := 11) (n := 17358)
      (by decide +kernel) (by decide))

end ConductorDescent.Unequal
