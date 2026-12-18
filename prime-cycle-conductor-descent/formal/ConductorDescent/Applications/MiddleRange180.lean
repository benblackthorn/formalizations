module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 180 through 191
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_180 : Span 180 12 :=
  single (a := 180) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 181) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 182) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 183) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 184) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 185) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 186) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 187) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 188) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 189) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 190) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 191) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
