module

public import ConductorDescent.Applications.TwinData

/-!
# Trace equations for records 49583 to 51630

Each window uses the actual number of simple sites
in the indicated records.
-/

public section

namespace ConductorDescent.Twin

theorem block_49583 : Clear 49583 2048 :=
  window (a := 49583) (w := 256) (k := 9) (by decide +kernel) (by decide)
    |>.append (window (a := 49839) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 50095) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 50351) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 50607) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 50863) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 51119) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 51375) (w := 256) (k := 9) (by decide +kernel) (by decide))

end ConductorDescent.Twin
