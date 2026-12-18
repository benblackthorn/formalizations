module

public import ConductorDescent.Applications.TwinAccounting

/-!
# Counts for ten-sets 24726 to 24738

The number of free sites is checked before each trit search.
-/

public section

namespace ConductorDescent.Twin

theorem count_24726 : Budget 24726 13 5382 :=
  Budget.piece (a := 24726) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 24728) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24730) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24732) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24734) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24736) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24738) (w := 1) (d := 10) (n := 414)
      (by decide +kernel) (by decide))

end ConductorDescent.Twin
