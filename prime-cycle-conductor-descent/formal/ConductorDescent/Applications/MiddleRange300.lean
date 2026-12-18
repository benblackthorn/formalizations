module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 300 through 311
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_300 : Span 300 12 :=
  single (a := 300) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 301) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 302) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 303) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 304) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 305) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 306) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 307) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 308) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 309) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 310) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 311) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
