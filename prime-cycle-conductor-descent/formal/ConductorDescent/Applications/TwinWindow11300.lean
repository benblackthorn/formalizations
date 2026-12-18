module

public import ConductorDescent.Applications.TwinData

/-!
# Trace equations for records 11300 to 27683

Each window uses the actual number of simple sites
in the indicated records.
-/

public section

namespace ConductorDescent.Twin

theorem block_11300 : Clear 11300 16384 :=
  window (a := 11300) (w := 2048) (k := 5) (by decide +kernel) (by decide)
    |>.append (window (a := 13348) (w := 2048) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 15396) (w := 2048) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 17444) (w := 2048) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 19492) (w := 2048) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 21540) (w := 2048) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 23588) (w := 2048) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 25636) (w := 2048) (k := 5) (by decide +kernel) (by decide))

end ConductorDescent.Twin
