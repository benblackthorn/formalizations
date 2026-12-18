module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 13

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 168 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD12_1 :
    walk (seed 12) (test true 2) 9 0x111600 0x1 = true := by
  decide +kernel

theorem fullD12 : check (seed 12) true = true :=
  passD12_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
