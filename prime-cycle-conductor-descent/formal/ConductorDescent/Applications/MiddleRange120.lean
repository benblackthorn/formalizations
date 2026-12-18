module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 120 through 131
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_120 : Span 120 12 :=
  single (a := 120) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 121) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 122) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 123) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 124) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 125) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 126) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 127) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 128) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 129) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 130) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 131) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
