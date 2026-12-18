module

public import ConductorDescent.Applications.TwinAccounting

/-!
# Counts for ten-sets 24694 to 24709

The number of free sites is checked before each trit search.
-/

public section

namespace ConductorDescent.Twin

theorem count_24694 : Budget 24694 16 6624 :=
  Budget.piece (a := 24694) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 24696) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24698) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24700) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24702) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24704) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24706) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24708) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))

end ConductorDescent.Twin
