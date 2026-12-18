module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 264 through 275
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_264 : Span 264 12 :=
  single (a := 264) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 265) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 266) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 267) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 268) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 269) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 270) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 271) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 272) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 273) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 274) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 275) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
