module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 192 through 203
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_192 : Span 192 12 :=
  single (a := 192) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 193) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 194) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 195) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 196) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 197) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 198) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 199) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 200) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 201) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 202) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 203) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
