module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 7, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 240 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC6_03564 :
    walk (seed 6) (test false 4) 5 0x111110000000 0x46530 = true := by
  decide +kernel

theorem passC6_03567 :
    walk (seed 6) (test false 4) 5 0x111100010000 0x76530 = true := by
  decide +kernel

theorem passC6_035684 :
    walk (seed 6) (test false 4) 4 0x111010000000 0x486530 = true := by
  decide +kernel

theorem passC6_035687 :
    walk (seed 6) (test false 4) 4 0x111000010000 0x786530 = true := by
  decide +kernel

theorem passC6_0356894 :
    walk (seed 6) (test false 4) 3 0x110010000000 0x4986530 = true := by
  decide +kernel

theorem passC6_0356897 :
    walk (seed 6) (test false 4) 3 0x110000010000 0x7986530 = true := by
  decide +kernel

theorem passC6_035689a :
    walk (seed 6) (test false 4) 3 0x100010010000 0xa986530 = true := by
  decide +kernel

theorem passC6_035689b :
    walk (seed 6) (test false 4) 3 0x10010010000 0xb986530 = true := by
  decide +kernel

theorem passC6_03569 :
    walk (seed 6) (test false 4) 5 0x110110010000 0x96530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
