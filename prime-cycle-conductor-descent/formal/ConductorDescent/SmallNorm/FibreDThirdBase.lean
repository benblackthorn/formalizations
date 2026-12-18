module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 8

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 252 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD7_1 :
    walk (seed 7) (test true 1) 9 0x216 0x1 = true := by
  decide +kernel

theorem fullD7 : check (seed 7) true = true :=
  passD7_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
