module

public import ConductorDescent.Applications.TwinAccounting

/-!
# Counts for ten-sets 24630 to 24645

The number of free sites is checked before each trit search.
-/

public section

namespace ConductorDescent.Twin

theorem count_24630 : Budget 24630 16 6624 :=
  Budget.piece (a := 24630) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 24632) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24634) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24636) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24638) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24640) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24642) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24644) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))

end ConductorDescent.Twin
