module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 16

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1008 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC15_1 :
    walk (seed 15) (test false 3) 9 0x111005100 0x1 = true := by
  decide +kernel

theorem fullC15 : check (seed 15) false = true :=
  passC15_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
