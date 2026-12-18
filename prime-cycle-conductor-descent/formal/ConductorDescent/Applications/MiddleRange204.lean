module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 204 through 215
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_204 : Span 204 12 :=
  single (a := 204) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 205) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 206) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 207) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 208) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 209) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 210) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 211) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 212) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 213) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 214) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 215) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
