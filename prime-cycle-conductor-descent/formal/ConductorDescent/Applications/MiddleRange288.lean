module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 288 through 299
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_288 : Span 288 12 :=
  single (a := 288) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 289) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 290) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 291) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 292) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 293) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 294) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 295) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 296) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 297) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 298) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 299) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
