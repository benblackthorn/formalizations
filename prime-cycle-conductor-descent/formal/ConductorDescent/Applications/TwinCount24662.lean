module

public import ConductorDescent.Applications.TwinAccounting

/-!
# Counts for ten-sets 24662 to 24677

The number of free sites is checked before each trit search.
-/

public section

namespace ConductorDescent.Twin

theorem count_24662 : Budget 24662 16 6624 :=
  Budget.piece (a := 24662) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 24664) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24666) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24668) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24670) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24672) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24674) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24676) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))

end ConductorDescent.Twin
