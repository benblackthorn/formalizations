module

public import ConductorDescent.Applications.TwinData

/-!
# Trace equations for records 41391 to 43438

Each window uses the actual number of simple sites
in the indicated records.
-/

public section

namespace ConductorDescent.Twin

theorem block_41391 : Clear 41391 2048 :=
  window (a := 41391) (w := 256) (k := 9) (by decide +kernel) (by decide)
    |>.append (window (a := 41647) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 41903) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 42159) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 42415) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 42671) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 42927) (w := 256) (k := 9) (by decide +kernel) (by decide))
    |>.append (window (a := 43183) (w := 256) (k := 9) (by decide +kernel) (by decide))

end ConductorDescent.Twin
