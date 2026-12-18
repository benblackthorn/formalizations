module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 108 through 119
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_108 : Span 108 12 :=
  single (a := 108) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 109) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 110) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 111) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 112) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 113) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 114) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 115) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 116) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 117) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 118) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 119) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
