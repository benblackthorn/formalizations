module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 11

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1008 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC10_1 :
    walk (seed 10) (test false 2) 9 0x111105 0x1 = true := by
  decide +kernel

theorem fullC10 : check (seed 10) false = true :=
  passC10_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
