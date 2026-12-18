module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 312 through 323
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_312 : Span 312 12 :=
  single (a := 312) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 313) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 314) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 315) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 316) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 317) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 318) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 319) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 320) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 321) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 322) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 323) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
