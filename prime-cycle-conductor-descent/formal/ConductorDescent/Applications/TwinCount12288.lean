module

public import ConductorDescent.Applications.TwinAccounting

/-!
# Counts for ten-sets 12288 to 16383

The number of free sites is checked before each trit search.
-/

public section

namespace ConductorDescent.Twin

theorem count_12288 : Budget 12288 4096 17 :=
  Budget.piece (a := 12288) (w := 512) (d := 5) (n := 0)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 12800) (w := 512) (d := 5) (n := 1)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 13312) (w := 512) (d := 5) (n := 3)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 13824) (w := 512) (d := 5) (n := 4)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 14336) (w := 512) (d := 5) (n := 5)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 14848) (w := 512) (d := 5) (n := 1)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 15360) (w := 512) (d := 5) (n := 1)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 15872) (w := 512) (d := 5) (n := 2)
      (by decide +kernel) (by decide))

end ConductorDescent.Twin
