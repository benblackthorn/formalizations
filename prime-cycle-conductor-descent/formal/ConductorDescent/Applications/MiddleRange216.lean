module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 216 through 227
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_216 : Span 216 12 :=
  single (a := 216) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 217) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 218) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 219) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 220) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 221) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 222) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 223) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 224) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 225) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 226) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 227) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
