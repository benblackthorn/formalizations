module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 4, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 1880 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD3_100 :
    walk (seed 3) (test true 3) 7 0x111111100 0x1 = true := by
  decide +kernel

theorem passD3_102 :
    walk (seed 3) (test true 3) 7 0x111111001 0x201 = true := by
  decide +kernel

theorem passD3_1030 :
    walk (seed 3) (test true 3) 6 0x111110100 0x301 = true := by
  decide +kernel

theorem passD3_1032 :
    walk (seed 3) (test true 3) 6 0x111110001 0x2301 = true := by
  decide +kernel

theorem passD3_1034 :
    walk (seed 3) (test true 3) 6 0x111100101 0x4301 = true := by
  decide +kernel

theorem passD3_1035 :
    walk (seed 3) (test true 3) 6 0x111010101 0x5301 = true := by
  decide +kernel

theorem passD3_10360 :
    walk (seed 3) (test true 3) 5 0x110110100 0x6301 = true := by
  decide +kernel

theorem passD3_10362 :
    walk (seed 3) (test true 3) 5 0x110110001 0x26301 = true := by
  decide +kernel

theorem passD3_10364 :
    walk (seed 3) (test true 3) 5 0x110100101 0x46301 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
