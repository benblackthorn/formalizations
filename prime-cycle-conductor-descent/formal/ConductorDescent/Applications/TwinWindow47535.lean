module

public import ConductorDescent.Applications.TwinData

/-!
# Trace equations for records 47535 to 49582

Each window uses the actual number of simple sites
in the indicated records.
-/

public section

namespace ConductorDescent.Twin

theorem block_47535 : Clear 47535 2048 :=
  window (a := 47535) (w := 256) (k := 9) (by decide +kernel) (by decide)
    |>.append (window (a := 47791) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 48047) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 48303) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 48559) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 48815) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 49071) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 49327) (w := 256) (k := 9) (by decide +kernel) (by decide))

end ConductorDescent.Twin
