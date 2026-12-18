module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 96 through 107
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_96 : Span 96 12 :=
  single (a := 96) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 97) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 98) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 99) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 100) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 101) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 102) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 103) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 104) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 105) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 106) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 107) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
