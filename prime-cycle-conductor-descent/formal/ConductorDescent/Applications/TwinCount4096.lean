module

public import ConductorDescent.Applications.TwinAccounting

/-!
# Counts for ten-sets 4096 to 8191

The number of free sites is checked before each trit search.
-/

public section

namespace ConductorDescent.Twin

theorem count_4096 : Budget 4096 4096 32 :=
  Budget.piece (a := 4096) (w := 512) (d := 5) (n := 6)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 4608) (w := 512) (d := 5) (n := 7)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 5120) (w := 512) (d := 5) (n := 2)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 5632) (w := 512) (d := 5) (n := 6)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 6144) (w := 512) (d := 5) (n := 3)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 6656) (w := 512) (d := 5) (n := 5)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 7168) (w := 512) (d := 5) (n := 1)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 7680) (w := 512) (d := 5) (n := 2)
      (by decide +kernel) (by decide))

end ConductorDescent.Twin
