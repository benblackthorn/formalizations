module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 7, part 5

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 194 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD6_036759a :
    walk (seed 6) (test true 4) 3 0x100100010000 0xa957630 = true := by
  decide +kernel

theorem passD6_036759b :
    walk (seed 6) (test true 4) 3 0x10100010000 0xb957630 = true := by
  decide +kernel

theorem passD6_03678 :
    walk (seed 6) (test true 4) 5 0x111000110000 0x87630 = true := by
  decide +kernel

theorem passD6_036794 :
    walk (seed 6) (test true 4) 4 0x110100100000 0x497630 = true := by
  decide +kernel

theorem passD6_036795 :
    walk (seed 6) (test true 4) 4 0x110100010000 0x597630 = true := by
  decide +kernel

theorem passD6_036798 :
    walk (seed 6) (test true 4) 4 0x110000110000 0x897630 = true := by
  decide +kernel

theorem passD6_03679a :
    walk (seed 6) (test true 4) 4 0x100100110000 0xa97630 = true := by
  decide +kernel

theorem passD6_03679b :
    walk (seed 6) (test true 4) 4 0x10100110000 0xb97630 = true := by
  decide +kernel

theorem passD6_036845 :
    walk (seed 6) (test true 4) 4 0x111010000000 0x548630 = true := by
  decide +kernel

theorem passD6_036847 :
    walk (seed 6) (test true 4) 4 0x111000100000 0x748630 = true := by
  decide +kernel

theorem passD6_0368495 :
    walk (seed 6) (test true 4) 3 0x110010000000 0x5948630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
