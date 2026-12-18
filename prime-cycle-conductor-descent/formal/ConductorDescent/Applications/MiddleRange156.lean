module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 156 through 167
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_156 : Span 156 12 :=
  single (a := 156) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 157) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 158) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 159) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 160) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 161) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 162) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 163) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 164) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 165) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 166) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 167) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
