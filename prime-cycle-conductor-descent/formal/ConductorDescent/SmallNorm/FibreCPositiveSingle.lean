module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 5

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 560 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC4_0 :
    walk (seed 4) (test false 2) 9 0x333000 0x0 = true := by
  decide +kernel

theorem fullC4 : check (seed 4) false = true :=
  passC4_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre
