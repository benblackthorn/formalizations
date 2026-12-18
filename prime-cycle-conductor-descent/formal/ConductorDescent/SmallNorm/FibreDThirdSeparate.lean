module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 16

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1008 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD15_1 :
    walk (seed 15) (test true 3) 9 0x111005100 0x1 = true := by
  decide +kernel

theorem fullD15 : check (seed 15) true = true :=
  passD15_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
