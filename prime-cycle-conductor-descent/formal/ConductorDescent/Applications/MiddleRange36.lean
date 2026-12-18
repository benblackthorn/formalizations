module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 36 through 47
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_36 : Span 36 12 :=
  single (a := 36) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 37) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 38) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 39) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 40) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 41) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 42) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 43) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 44) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 45) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 46) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 47) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
