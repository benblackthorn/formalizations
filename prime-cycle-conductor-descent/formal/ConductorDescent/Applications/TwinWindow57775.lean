module

public import ConductorDescent.Applications.TwinData

/-!
# Trace equations for records 57775 to 59802

Each window uses the actual number of simple sites
in the indicated records.
-/

public section

namespace ConductorDescent.Twin

theorem block_57775 : Clear 57775 2028 :=
  window (a := 57775) (w := 256) (k := 9) (by decide +kernel) (by decide)
    |>.append (window (a := 58031) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 58287) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 58543) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 58799) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 59055) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 59311) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 59567) (w := 236) (k := 9) (by decide +kernel) (by decide))

end ConductorDescent.Twin
