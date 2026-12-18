module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1260 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC0_1 :
    walk (seed 0) (test false 1) 9 0x324 0x1 = true := by
  decide +kernel

theorem fullC0 : check (seed 0) false = true :=
  passC0_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
