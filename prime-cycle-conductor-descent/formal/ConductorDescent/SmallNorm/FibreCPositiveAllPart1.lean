module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 7, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 320 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC6_0345 :
    walk (seed 6) (test false 4) 6 0x111111000000 0x5430 = true := by
  decide +kernel

theorem passC6_03465 :
    walk (seed 6) (test false 4) 5 0x111110000000 0x56430 = true := by
  decide +kernel

theorem passC6_034675 :
    walk (seed 6) (test false 4) 4 0x111100000000 0x576430 = true := by
  decide +kernel

theorem passC6_034678 :
    walk (seed 6) (test false 4) 4 0x111000100000 0x876430 = true := by
  decide +kernel

theorem passC6_034679 :
    walk (seed 6) (test false 4) 4 0x110100100000 0x976430 = true := by
  decide +kernel

theorem passC6_03468 :
    walk (seed 6) (test false 4) 5 0x111010100000 0x86430 = true := by
  decide +kernel

theorem passC6_03469 :
    walk (seed 6) (test false 4) 5 0x110110100000 0x96430 = true := by
  decide +kernel

theorem passC6_0354 :
    walk (seed 6) (test false 4) 6 0x111111000000 0x4530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
