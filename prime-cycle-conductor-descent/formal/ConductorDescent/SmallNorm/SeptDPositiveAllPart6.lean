module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 7, part 6

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 222.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_035694b :
    walk (seed 6) (evaluate true 6) 3 0x10110000000 0xb496530 = true := by
  decide +kernel

theorem testedD6_035697 :
    walk (seed 6) (evaluate true 6) 4 0x110100010000 0x796530 = true := by
  decide +kernel

theorem testedD6_035698 :
    walk (seed 6) (evaluate true 6) 4 0x110010010000 0x896530 = true := by
  decide +kernel

theorem testedD6_03569a :
    walk (seed 6) (evaluate true 6) 4 0x100110010000 0xa96530 = true := by
  decide +kernel

theorem testedD6_03569b :
    walk (seed 6) (evaluate true 6) 4 0x10110010000 0xb96530 = true := by
  decide +kernel

theorem testedD6_03645 :
    walk (seed 6) (evaluate true 6) 5 0x111110000000 0x54630 = true := by
  decide +kernel

theorem testedD6_03647 :
    walk (seed 6) (evaluate true 6) 5 0x111100100000 0x74630 = true := by
  decide +kernel

theorem testedD6_03648 :
    walk (seed 6) (evaluate true 6) 5 0x111010100000 0x84630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
