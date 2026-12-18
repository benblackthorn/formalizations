module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 240 through 251
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_240 : Span 240 12 :=
  single (a := 240) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 241) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 242) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 243) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 244) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 245) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 246) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 247) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 248) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 249) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 250) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 251) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
