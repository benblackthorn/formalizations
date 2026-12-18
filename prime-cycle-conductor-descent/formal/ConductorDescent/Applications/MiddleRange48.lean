module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 48 through 59
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_48 : Span 48 12 :=
  single (a := 48) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 49) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 50) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 51) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 52) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 53) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 54) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 55) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 56) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 57) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 58) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 59) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
