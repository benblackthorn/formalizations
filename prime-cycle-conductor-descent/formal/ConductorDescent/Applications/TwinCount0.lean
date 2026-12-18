module

public import ConductorDescent.Applications.TwinAccounting

/-!
# Counts for ten-sets 0 to 4095

The number of free sites is checked before each trit search.
-/

public section

namespace ConductorDescent.Twin

theorem count_0 : Budget 0 4096 34 :=
  Budget.piece (a := 0) (w := 512) (d := 5) (n := 8)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 512) (w := 512) (d := 5) (n := 4)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 1024) (w := 512) (d := 5) (n := 8)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 1536) (w := 512) (d := 5) (n := 1)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 2048) (w := 512) (d := 5) (n := 1)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 2560) (w := 512) (d := 5) (n := 5)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 3072) (w := 512) (d := 5) (n := 5)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 3584) (w := 512) (d := 5) (n := 2)
      (by decide +kernel) (by decide))

end ConductorDescent.Twin
