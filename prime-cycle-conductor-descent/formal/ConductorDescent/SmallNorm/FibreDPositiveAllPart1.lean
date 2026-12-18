module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 7, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 416 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD6_0345 :
    walk (seed 6) (test true 4) 6 0x111111000000 0x5430 = true := by
  decide +kernel

theorem passD6_03465 :
    walk (seed 6) (test true 4) 5 0x111110000000 0x56430 = true := by
  decide +kernel

theorem passD6_034675 :
    walk (seed 6) (test true 4) 4 0x111100000000 0x576430 = true := by
  decide +kernel

theorem passD6_034678 :
    walk (seed 6) (test true 4) 4 0x111000100000 0x876430 = true := by
  decide +kernel

theorem passD6_034679 :
    walk (seed 6) (test true 4) 4 0x110100100000 0x976430 = true := by
  decide +kernel

theorem passD6_03468 :
    walk (seed 6) (test true 4) 5 0x111010100000 0x86430 = true := by
  decide +kernel

theorem passD6_03469 :
    walk (seed 6) (test true 4) 5 0x110110100000 0x96430 = true := by
  decide +kernel

theorem passD6_0354 :
    walk (seed 6) (test true 4) 6 0x111111000000 0x4530 = true := by
  decide +kernel

theorem passD6_03564 :
    walk (seed 6) (test true 4) 5 0x111110000000 0x46530 = true := by
  decide +kernel

theorem passD6_03567 :
    walk (seed 6) (test true 4) 5 0x111100010000 0x76530 = true := by
  decide +kernel

theorem passD6_035684 :
    walk (seed 6) (test true 4) 4 0x111010000000 0x486530 = true := by
  decide +kernel

theorem passD6_035687 :
    walk (seed 6) (test true 4) 4 0x111000010000 0x786530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
