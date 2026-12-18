module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1260 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD0_1 :
    walk (seed 0) (test true 1) 9 0x324 0x1 = true := by
  decide +kernel

theorem fullD0 : check (seed 0) true = true :=
  passD0_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
