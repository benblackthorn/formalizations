module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 72 through 83
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_72 : Span 72 12 :=
  single (a := 72) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 73) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 74) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 75) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 76) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 77) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 78) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 79) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 80) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 81) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 82) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 83) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
