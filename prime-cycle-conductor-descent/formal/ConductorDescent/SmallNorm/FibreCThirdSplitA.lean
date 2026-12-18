module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 12

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 168 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC11_2 :
    walk (seed 11) (test false 2) 9 0x111060 0x2 = true := by
  decide +kernel

theorem fullC11 : check (seed 11) false = true :=
  passC11_2

end ConductorDescent.SmallNorm.Time.Ten.Fibre
