module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 24 through 35
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_24 : Span 24 12 :=
  single (a := 24) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 25) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 26) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 27) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 28) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 29) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 30) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 31) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 32) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 33) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 34) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 35) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
