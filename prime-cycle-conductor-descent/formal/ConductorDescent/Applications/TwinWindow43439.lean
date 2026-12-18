module

public import ConductorDescent.Applications.TwinData

/-!
# Trace equations for records 43439 to 45486

Each window uses the actual number of simple sites
in the indicated records.
-/

public section

namespace ConductorDescent.Twin

theorem block_43439 : Clear 43439 2048 :=
  window (a := 43439) (w := 256) (k := 9) (by decide +kernel) (by decide)
    |>.append (window (a := 43695) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 43951) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 44207) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 44463) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 44719) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 44975) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 45231) (w := 256) (k := 9) (by decide +kernel) (by decide))

end ConductorDescent.Twin
