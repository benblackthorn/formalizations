module

public import ConductorDescent.Applications.TwinAccounting

/-!
# Counts for ten-sets 24710 to 24725

The number of free sites is checked before each trit search.
-/

public section

namespace ConductorDescent.Twin

theorem count_24710 : Budget 24710 16 6624 :=
  Budget.piece (a := 24710) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 24712) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24714) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24716) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24718) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24720) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24722) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24724) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))

end ConductorDescent.Twin
