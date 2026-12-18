module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 132 through 143
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_132 : Span 132 12 :=
  single (a := 132) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 133) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 134) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 135) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 136) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 137) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 138) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 139) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 140) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 141) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 142) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 143) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
