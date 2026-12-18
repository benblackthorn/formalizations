module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 2, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 3360 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD1_130 :
    walk (seed 1) (test true 2) 7 0x110212 0x31 = true := by
  decide +kernel

theorem passD1_131 :
    walk (seed 1) (test true 2) 7 0x110203 0x131 = true := by
  decide +kernel

theorem passD1_132 :
    walk (seed 1) (test true 2) 7 0x110113 0x231 = true := by
  decide +kernel

theorem passD1_134 :
    walk (seed 1) (test true 2) 7 0x100213 0x431 = true := by
  decide +kernel

theorem passD1_135 :
    walk (seed 1) (test true 2) 7 0x10213 0x531 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
