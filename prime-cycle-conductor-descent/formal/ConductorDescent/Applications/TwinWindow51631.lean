module

public import ConductorDescent.Applications.TwinData

/-!
# Trace equations for records 51631 to 53678

Each window uses the actual number of simple sites
in the indicated records.
-/

public section

namespace ConductorDescent.Twin

theorem block_51631 : Clear 51631 2048 :=
  window (a := 51631) (w := 256) (k := 9) (by decide +kernel) (by decide)
    |>.append (window (a := 51887) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 52143) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 52399) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 52655) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 52911) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 53167) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 53423) (w := 256) (k := 9) (by decide +kernel) (by decide))

end ConductorDescent.Twin
