module

public import ConductorDescent.Applications.TwinData

/-!
# Trace equations for records 27684 to 41390

Each window uses the actual number of simple sites
in the indicated records.
-/

public section

namespace ConductorDescent.Twin

theorem block_27684 : Clear 27684 13707 :=
  window (a := 27684) (w := 2048) (k := 5) (by decide +kernel) (by decide)
    |>.append (window (a := 29732) (w := 2048) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 31780) (w := 2048) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 33828) (w := 2048) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 35876) (w := 2048) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 37924) (w := 2048) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 39972) (w := 1297) (k := 5) (by decide +kernel) (by decide))
    |>.append (window (a := 41269) (w := 122) (k := 7) (by decide +kernel) (by decide))

end ConductorDescent.Twin
