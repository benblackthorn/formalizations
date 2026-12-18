module

public import ConductorDescent.Applications.MiddleMatrix

/-!
# Middle-level checks at mask indices 144 through 155
-/

public section

namespace ConductorDescent.MiddleMasks

theorem range_144 : Span 144 12 :=
  single (a := 144) (by decide +kernel) (by decide +kernel)
    |>.append (single (a := 145) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 146) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 147) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 148) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 149) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 150) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 151) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 152) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 153) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 154) (by decide +kernel) (by decide +kernel))
    |>.append (single (a := 155) (by decide +kernel) (by decide +kernel))

end ConductorDescent.MiddleMasks
