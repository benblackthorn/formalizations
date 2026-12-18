module

public import ConductorDescent.Applications.TwinAccounting

/-!
# Counts for ten-sets 20480 to 23871

The number of free sites is checked before each trit search.
-/

public section

namespace ConductorDescent.Twin

theorem count_20480 : Budget 20480 3392 91 :=
  Budget.piece (a := 20480) (w := 512) (d := 5) (n := 0)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 20992) (w := 512) (d := 5) (n := 6)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 21504) (w := 512) (d := 5) (n := 2)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 22016) (w := 512) (d := 5) (n := 2)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 22528) (w := 512) (d := 5) (n := 2)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 23040) (w := 512) (d := 5) (n := 1)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 23552) (w := 160) (d := 5) (n := 1)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 23712) (w := 160) (d := 6) (n := 77)
      (by decide +kernel) (by decide))

end ConductorDescent.Twin
