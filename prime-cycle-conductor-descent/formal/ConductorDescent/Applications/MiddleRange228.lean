module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 228 through 239
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_228 : Span 228 12 :=
  single (a := 228) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 229) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 230) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 231) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 232) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 233) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 234) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 235) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 236) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 237) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 238) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 239) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
