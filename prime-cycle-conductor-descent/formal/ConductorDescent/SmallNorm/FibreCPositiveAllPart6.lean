module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Cyclic time, projected inventory 7, part 6

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 194 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC6_036759b :
    walk (seed 6) (test false 4) 3 0x10100010000 0xb957630 = true := by
  decide +kernel

theorem passC6_03678 :
    walk (seed 6) (test false 4) 5 0x111000110000 0x87630 = true := by
  decide +kernel

theorem passC6_03679 :
    walk (seed 6) (test false 4) 5 0x110100110000 0x97630 = true := by
  decide +kernel

theorem passC6_036845 :
    walk (seed 6) (test false 4) 4 0x111010000000 0x548630 = true := by
  decide +kernel

theorem passC6_036847 :
    walk (seed 6) (test false 4) 4 0x111000100000 0x748630 = true := by
  decide +kernel

theorem passC6_0368495 :
    walk (seed 6) (test false 4) 3 0x110010000000 0x5948630 = true := by
  decide +kernel

theorem passC6_0368497 :
    walk (seed 6) (test false 4) 3 0x110000100000 0x7948630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
