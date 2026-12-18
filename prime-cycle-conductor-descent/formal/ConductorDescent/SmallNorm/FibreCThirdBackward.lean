module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 10

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 36 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC9_0 :
    walk (seed 9) (test false 1) 9 0x720 0x0 = true := by
  decide +kernel

theorem fullC9 : check (seed 9) false = true :=
  passC9_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre
