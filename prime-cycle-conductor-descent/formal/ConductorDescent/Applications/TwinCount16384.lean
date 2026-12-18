module

public import ConductorDescent.Applications.TwinAccounting

/-!
# Counts for ten-sets 16384 to 20479

The number of free sites is checked before each trit search.
-/

public section

namespace ConductorDescent.Twin

theorem count_16384 : Budget 16384 4096 22 :=
  Budget.piece (a := 16384) (w := 512) (d := 5) (n := 2)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 16896) (w := 512) (d := 5) (n := 3)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 17408) (w := 512) (d := 5) (n := 2)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 17920) (w := 512) (d := 5) (n := 3)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 18432) (w := 512) (d := 5) (n := 1)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 18944) (w := 512) (d := 5) (n := 5)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 19456) (w := 512) (d := 5) (n := 3)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 19968) (w := 512) (d := 5) (n := 3)
      (by decide +kernel) (by decide))

end ConductorDescent.Twin
