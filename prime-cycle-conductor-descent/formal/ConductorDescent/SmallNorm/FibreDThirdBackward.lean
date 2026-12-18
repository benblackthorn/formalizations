module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 10

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 36 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD9_0 :
    walk (seed 9) (test true 1) 9 0x720 0x0 = true := by
  decide +kernel

theorem fullD9 : check (seed 9) true = true :=
  passD9_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre
