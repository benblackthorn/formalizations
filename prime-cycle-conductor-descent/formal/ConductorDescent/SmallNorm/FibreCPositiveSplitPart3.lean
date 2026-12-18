module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 4, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 2520 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC3_132 :
    walk (seed 3) (test false 3) 7 0x111110002 0x231 = true := by
  decide +kernel

theorem passC3_134 :
    walk (seed 3) (test false 3) 7 0x111100102 0x431 = true := by
  decide +kernel

theorem passC3_1350 :
    walk (seed 3) (test false 3) 6 0x111010101 0x531 = true := by
  decide +kernel

theorem passC3_1352 :
    walk (seed 3) (test false 3) 6 0x111010002 0x2531 = true := by
  decide +kernel

theorem passC3_1354 :
    walk (seed 3) (test false 3) 6 0x111000102 0x4531 = true := by
  decide +kernel

theorem passC3_1356 :
    walk (seed 3) (test false 3) 6 0x110010102 0x6531 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
