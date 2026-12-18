module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 0 through 11
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_0 : Span 0 12 :=
  single (a := 0) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 1) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 2) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 3) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 4) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 5) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 6) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 7) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 8) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 9) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 10) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 11) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
