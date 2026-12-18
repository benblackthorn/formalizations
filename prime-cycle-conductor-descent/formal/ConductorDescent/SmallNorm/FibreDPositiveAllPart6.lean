module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 7, part 6

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 122 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD6_0368497 :
    walk (seed 6) (test true 4) 3 0x110000100000 0x7948630 = true := by
  decide +kernel

theorem passD6_036849a :
    walk (seed 6) (test true 4) 3 0x100010100000 0xa948630 = true := by
  decide +kernel

theorem passD6_036849b :
    walk (seed 6) (test true 4) 3 0x10010100000 0xb948630 = true := by
  decide +kernel

theorem passD6_036854 :
    walk (seed 6) (test true 4) 4 0x111010000000 0x458630 = true := by
  decide +kernel

theorem passD6_036857 :
    walk (seed 6) (test true 4) 4 0x111000010000 0x758630 = true := by
  decide +kernel

theorem passD6_0368594 :
    walk (seed 6) (test true 4) 3 0x110010000000 0x4958630 = true := by
  decide +kernel

theorem passD6_0368597 :
    walk (seed 6) (test true 4) 3 0x110000010000 0x7958630 = true := by
  decide +kernel

theorem passD6_036859a :
    walk (seed 6) (test true 4) 3 0x100010010000 0xa958630 = true := by
  decide +kernel

theorem passD6_036859b :
    walk (seed 6) (test true 4) 3 0x10010010000 0xb958630 = true := by
  decide +kernel

theorem passD6_03687 :
    walk (seed 6) (test true 4) 5 0x111000110000 0x78630 = true := by
  decide +kernel

theorem passD6_036894 :
    walk (seed 6) (test true 4) 4 0x110010100000 0x498630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
