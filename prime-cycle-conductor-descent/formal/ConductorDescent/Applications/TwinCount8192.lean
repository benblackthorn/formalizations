module

public import ConductorDescent.Applications.TwinAccounting

/-!
# Counts for ten-sets 8192 to 12287

The number of free sites is checked before each trit search.
-/

public section

namespace ConductorDescent.Twin

theorem count_8192 : Budget 8192 4096 24 :=
  Budget.piece (a := 8192) (w := 512) (d := 5) (n := 1)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 8704) (w := 512) (d := 5) (n := 2)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 9216) (w := 512) (d := 5) (n := 4)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 9728) (w := 512) (d := 5) (n := 4)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 10240) (w := 512) (d := 5) (n := 4)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 10752) (w := 512) (d := 5) (n := 2)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 11264) (w := 512) (d := 5) (n := 5)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 11776) (w := 512) (d := 5) (n := 2)
      (by decide +kernel) (by decide))

end ConductorDescent.Twin
