module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 3, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 4410 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD2_100 :
    walk (seed 2) (test true 2) 7 0x222100 0x1 = true := by
  decide +kernel

theorem passD2_102 :
    walk (seed 2) (test true 2) 7 0x222001 0x201 = true := by
  decide +kernel

theorem passD2_103 :
    walk (seed 2) (test true 2) 7 0x221101 0x301 = true := by
  decide +kernel

theorem passD2_12 :
    walk (seed 2) (test true 2) 8 0x222002 0x21 = true := by
  decide +kernel

theorem passD2_130 :
    walk (seed 2) (test true 2) 7 0x221101 0x31 = true := by
  decide +kernel

theorem passD2_132 :
    walk (seed 2) (test true 2) 7 0x221002 0x231 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
