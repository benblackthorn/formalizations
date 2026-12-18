module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 276 through 287
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_276 : Span 276 12 :=
  single (a := 276) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 277) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 278) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 279) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 280) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 281) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 282) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 283) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 284) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 285) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 286) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 287) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
