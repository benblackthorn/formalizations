module

public import ConductorDescent.Applications.TwinData

/-!
# Trace equations for records 0 to 11299

Each window uses the actual number of simple sites
in the indicated records.
-/

public section

namespace ConductorDescent.Twin

theorem block_0 : Clear 0 11300 :=
  window (a := 0) (w := 5150) (k := 1) (by decide +kernel) (by decide)
    |>.append (window (a := 5150) (w := 6) (k := 3) (by decide +kernel) (by decide))
    |>.append (window (a := 5156) (w := 2048) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 7204) (w := 2048) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 9252) (w := 2048) (k := 5) (by decide +kernel) (by decide))

end ConductorDescent.Twin
