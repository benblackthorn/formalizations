module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 14

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 756 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD13_0 :
    walk (seed 13) (test true 2) 9 0x5220 0x0 = true := by
  decide +kernel

theorem fullD13 : check (seed 13) true = true :=
  passD13_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre
