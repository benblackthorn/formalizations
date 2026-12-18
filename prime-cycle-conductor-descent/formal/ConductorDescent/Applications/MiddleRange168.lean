module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 168 through 179
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_168 : Span 168 12 :=
  single (a := 168) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 169) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 170) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 171) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 172) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 173) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 174) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 175) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 176) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 177) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 178) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 179) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
