module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 15

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 504 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD14_1 :
    walk (seed 14) (test true 2) 9 0x116100 0x1 = true := by
  decide +kernel

theorem fullD14 : check (seed 14) true = true :=
  passD14_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
