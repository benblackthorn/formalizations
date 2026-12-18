module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 2, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1680 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC1_132 :
    walk (seed 1) (test false 2) 7 0x110113 0x231 = true := by
  decide +kernel

theorem passC1_134 :
    walk (seed 1) (test false 2) 7 0x100213 0x431 = true := by
  decide +kernel

theorem passC1_135 :
    walk (seed 1) (test false 2) 7 0x10213 0x531 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
