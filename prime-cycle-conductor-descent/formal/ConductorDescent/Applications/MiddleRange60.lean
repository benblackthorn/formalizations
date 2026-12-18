module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 60 through 71
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_60 : Span 60 12 :=
  single (a := 60) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 61) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 62) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 63) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 64) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 65) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 66) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 67) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 68) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 69) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 70) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 71) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
