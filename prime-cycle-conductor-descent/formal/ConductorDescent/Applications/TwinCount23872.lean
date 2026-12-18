module

public import ConductorDescent.Applications.TwinAccounting

/-!
# Counts for ten-sets 23872 to 24597

The number of free sites is checked before each trit search.
-/

public section

namespace ConductorDescent.Twin

theorem count_23872 : Budget 23872 726 1209 :=
  Budget.piece (a := 23872) (w := 160) (d := 6) (n := 93)
      (by decide +kernel) (by decide)
    |>.append (Budget.piece (a := 24032) (w := 160) (d := 6) (n := 58)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24192) (w := 160) (d := 6) (n := 67)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24352) (w := 160) (d := 6) (n := 71)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24512) (w := 62) (d := 6) (n := 20)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24574) (w := 21) (d := 7) (n := 63)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24595) (w := 1) (d := 8) (n := 9)
      (by decide +kernel) (by decide))
    |>.append (Budget.piece (a := 24596) (w := 2) (d := 10) (n := 828)
      (by decide +kernel) (by decide))

end ConductorDescent.Twin
