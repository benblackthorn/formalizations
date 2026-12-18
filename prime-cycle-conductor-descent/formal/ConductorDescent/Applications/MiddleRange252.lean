module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 252 through 263
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_252 : Span 252 12 :=
  single (a := 252) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 253) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 254) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 255) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 256) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 257) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 258) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 259) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 260) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 261) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 262) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 263) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
