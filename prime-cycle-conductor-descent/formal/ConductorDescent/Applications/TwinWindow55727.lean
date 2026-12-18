module

public import ConductorDescent.Applications.TwinData

/-!
# Trace equations for records 55727 to 57774

Each window uses the actual number of simple sites
in the indicated records.
-/

public section

namespace ConductorDescent.Twin

theorem block_55727 : Clear 55727 2048 :=
  window (a := 55727) (w := 256) (k := 9) (by decide +kernel) (by decide)
    |>.append (window (a := 55983) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 56239) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 56495) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 56751) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 57007) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 57263) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 57519) (w := 256) (k := 9) (by decide +kernel) (by decide))

end ConductorDescent.Twin
