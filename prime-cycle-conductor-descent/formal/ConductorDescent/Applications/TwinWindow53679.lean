module

public import ConductorDescent.Applications.TwinData

/-!
# Trace equations for records 53679 to 55726

Each window uses the actual number of simple sites
in the indicated records.
-/

public section

namespace ConductorDescent.Twin

theorem block_53679 : Clear 53679 2048 :=
  window (a := 53679) (w := 256) (k := 9) (by decide +kernel) (by decide)
    |>.append (window (a := 53935) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 54191) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 54447) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 54703) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 54959) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 55215) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 55471) (w := 256) (k := 9) (by decide +kernel) (by decide))

end ConductorDescent.Twin
