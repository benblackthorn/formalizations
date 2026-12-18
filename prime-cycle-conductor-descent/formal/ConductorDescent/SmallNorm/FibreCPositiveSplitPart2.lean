module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 4, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 2520 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC3_123 :
    walk (seed 3) (test false 3) 7 0x111110002 0x321 = true := by
  decide +kernel

theorem passC3_1300 :
    walk (seed 3) (test false 3) 6 0x111110100 0x31 = true := by
  decide +kernel

theorem passC3_1302 :
    walk (seed 3) (test false 3) 6 0x111110001 0x2031 = true := by
  decide +kernel

theorem passC3_1304 :
    walk (seed 3) (test false 3) 6 0x111100101 0x4031 = true := by
  decide +kernel

theorem passC3_1305 :
    walk (seed 3) (test false 3) 6 0x111010101 0x5031 = true := by
  decide +kernel

theorem passC3_1306 :
    walk (seed 3) (test false 3) 6 0x110110101 0x6031 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
