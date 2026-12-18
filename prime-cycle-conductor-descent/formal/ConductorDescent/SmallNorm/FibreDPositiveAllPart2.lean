module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 7, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 264 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD6_035689 :
    walk (seed 6) (test true 4) 4 0x110010010000 0x986530 = true := by
  decide +kernel

theorem passD6_03569 :
    walk (seed 6) (test true 4) 5 0x110110010000 0x96530 = true := by
  decide +kernel

theorem passD6_03645 :
    walk (seed 6) (test true 4) 5 0x111110000000 0x54630 = true := by
  decide +kernel

theorem passD6_036475 :
    walk (seed 6) (test true 4) 4 0x111100000000 0x574630 = true := by
  decide +kernel

theorem passD6_036478 :
    walk (seed 6) (test true 4) 4 0x111000100000 0x874630 = true := by
  decide +kernel

theorem passD6_036479 :
    walk (seed 6) (test true 4) 4 0x110100100000 0x974630 = true := by
  decide +kernel

theorem passD6_03648 :
    walk (seed 6) (test true 4) 5 0x111010100000 0x84630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
