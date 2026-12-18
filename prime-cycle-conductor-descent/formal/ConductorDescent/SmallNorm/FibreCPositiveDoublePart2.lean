module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 3, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 3150 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC2_133 :
    walk (seed 2) (test false 2) 7 0x220102 0x331 = true := by
  decide +kernel

theorem passC2_134 :
    walk (seed 2) (test false 2) 7 0x211102 0x431 = true := by
  decide +kernel

theorem passC2_135 :
    walk (seed 2) (test false 2) 7 0x121102 0x531 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
