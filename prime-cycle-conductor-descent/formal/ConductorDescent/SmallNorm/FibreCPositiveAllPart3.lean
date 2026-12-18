module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 7, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 240 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC6_03645 :
    walk (seed 6) (test false 4) 5 0x111110000000 0x54630 = true := by
  decide +kernel

theorem passC6_036475 :
    walk (seed 6) (test false 4) 4 0x111100000000 0x574630 = true := by
  decide +kernel

theorem passC6_036478 :
    walk (seed 6) (test false 4) 4 0x111000100000 0x874630 = true := by
  decide +kernel

theorem passC6_0364795 :
    walk (seed 6) (test false 4) 3 0x110100000000 0x5974630 = true := by
  decide +kernel

theorem passC6_0364798 :
    walk (seed 6) (test false 4) 3 0x110000100000 0x8974630 = true := by
  decide +kernel

theorem passC6_036479a :
    walk (seed 6) (test false 4) 3 0x100100100000 0xa974630 = true := by
  decide +kernel

theorem passC6_036479b :
    walk (seed 6) (test false 4) 3 0x10100100000 0xb974630 = true := by
  decide +kernel

theorem passC6_03648 :
    walk (seed 6) (test false 4) 5 0x111010100000 0x84630 = true := by
  decide +kernel

theorem passC6_03649 :
    walk (seed 6) (test false 4) 5 0x110110100000 0x94630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
