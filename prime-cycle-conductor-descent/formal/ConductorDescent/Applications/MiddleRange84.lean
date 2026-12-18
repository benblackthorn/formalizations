module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 84 through 95
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_84 : Span 84 12 :=
  single (a := 84) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 85) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 86) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 87) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 88) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 89) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 90) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 91) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 92) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 93) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 94) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 95) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
