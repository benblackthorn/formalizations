module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Dihedral time, projected inventory 7, part 7

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 312 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD6_036895 :
    walk (seed 6) (test true 4) 4 0x110010010000 0x598630 = true := by
  decide +kernel

theorem passD6_036897 :
    walk (seed 6) (test true 4) 4 0x110000110000 0x798630 = true := by
  decide +kernel

theorem passD6_03689a :
    walk (seed 6) (test true 4) 4 0x100010110000 0xa98630 = true := by
  decide +kernel

theorem passD6_03689b :
    walk (seed 6) (test true 4) 4 0x10010110000 0xb98630 = true := by
  decide +kernel

theorem passD6_036945 :
    walk (seed 6) (test true 4) 4 0x110110000000 0x549630 = true := by
  decide +kernel

theorem passD6_036947 :
    walk (seed 6) (test true 4) 4 0x110100100000 0x749630 = true := by
  decide +kernel

theorem passD6_036948 :
    walk (seed 6) (test true 4) 4 0x110010100000 0x849630 = true := by
  decide +kernel

theorem passD6_03694a :
    walk (seed 6) (test true 4) 4 0x100110100000 0xa49630 = true := by
  decide +kernel

theorem passD6_03694b :
    walk (seed 6) (test true 4) 4 0x10110100000 0xb49630 = true := by
  decide +kernel

theorem passD6_036954 :
    walk (seed 6) (test true 4) 4 0x110110000000 0x459630 = true := by
  decide +kernel

theorem passD6_036957 :
    walk (seed 6) (test true 4) 4 0x110100010000 0x759630 = true := by
  decide +kernel

theorem passD6_036958 :
    walk (seed 6) (test true 4) 4 0x110010010000 0x859630 = true := by
  decide +kernel

theorem passD6_03695a :
    walk (seed 6) (test true 4) 4 0x100110010000 0xa59630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre
