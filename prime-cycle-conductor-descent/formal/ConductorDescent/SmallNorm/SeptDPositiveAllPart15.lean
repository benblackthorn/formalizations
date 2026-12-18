module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 7, part 15

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 264.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_03684 :
    walk (seed 6) (evaluate true 6) 5 0x111010100000 0x48630 = true := by
  decide +kernel

theorem testedD6_03685 :
    walk (seed 6) (evaluate true 6) 5 0x111010010000 0x58630 = true := by
  decide +kernel

theorem testedD6_03687 :
    walk (seed 6) (evaluate true 6) 5 0x111000110000 0x78630 = true := by
  decide +kernel

theorem testedD6_036894 :
    walk (seed 6) (evaluate true 6) 4 0x110010100000 0x498630 = true := by
  decide +kernel

theorem testedD6_036895 :
    walk (seed 6) (evaluate true 6) 4 0x110010010000 0x598630 = true := by
  decide +kernel

theorem testedD6_036897 :
    walk (seed 6) (evaluate true 6) 4 0x110000110000 0x798630 = true := by
  decide +kernel

theorem testedD6_03689a :
    walk (seed 6) (evaluate true 6) 4 0x100010110000 0xa98630 = true := by
  decide +kernel

theorem testedD6_03689b :
    walk (seed 6) (evaluate true 6) 4 0x10010110000 0xb98630 = true := by
  decide +kernel

theorem testedD6_036945 :
    walk (seed 6) (evaluate true 6) 4 0x110110000000 0x549630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
