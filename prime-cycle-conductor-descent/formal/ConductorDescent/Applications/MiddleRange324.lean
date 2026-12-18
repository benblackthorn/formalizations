module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 324 through 326
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_324 : Span 324 3 :=
  single (a := 324) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 325) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 326) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
