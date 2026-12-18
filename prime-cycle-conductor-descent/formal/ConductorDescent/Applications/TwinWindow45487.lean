module

public import ConductorDescent.Applications.TwinData

/-!
# Trace equations for records 45487 to 47534

Each window uses the actual number of simple sites
in the indicated records.
-/

public section

namespace ConductorDescent.Twin

theorem block_45487 : Clear 45487 2048 :=
  window (a := 45487) (w := 256) (k := 9) (by decide +kernel) (by decide)
    |>.append (window (a := 45743) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 45999) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 46255) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 46511) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 46767) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 47023) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 47279) (w := 256) (k := 9) (by decide +kernel) (by decide))

end ConductorDescent.Twin
