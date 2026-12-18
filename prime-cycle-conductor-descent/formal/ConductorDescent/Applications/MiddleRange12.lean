module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 12 through 23
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_12 : Span 12 12 :=
  single (a := 12) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 13) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 14) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 15) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 16) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 17) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 18) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 19) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 20) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 21) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 22) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 23) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
