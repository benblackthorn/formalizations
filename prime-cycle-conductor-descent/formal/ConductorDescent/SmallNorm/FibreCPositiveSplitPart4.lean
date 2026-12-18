module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 4, part 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 2160 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC3_1360 :
    walk (seed 3) (test false 3) 6 0x110110101 0x631 = true := by
  decide +kernel

theorem passC3_1362 :
    walk (seed 3) (test false 3) 6 0x110110002 0x2631 = true := by
  decide +kernel

theorem passC3_1364 :
    walk (seed 3) (test false 3) 6 0x110100102 0x4631 = true := by
  decide +kernel

theorem passC3_1365 :
    walk (seed 3) (test false 3) 6 0x110010102 0x5631 = true := by
  decide +kernel

theorem passC3_1367 :
    walk (seed 3) (test false 3) 6 0x100110102 0x7631 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
