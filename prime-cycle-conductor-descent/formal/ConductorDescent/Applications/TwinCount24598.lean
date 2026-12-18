module

public import ConductorDescent.Applications.TwinAccounting

/-!
# Counts for ten-sets 24598 to 24613

The number of free sites is checked before each trit search.
-/

public section

namespace ConductorDescent.Twin

theorem count_24598 : Budget 24598 16 6624 :=
  Budget.piece (a := 24598) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 24600) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24602) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24604) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24606) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24608) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24610) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24612) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))

end ConductorDescent.Twin
