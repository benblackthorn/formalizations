module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 7, part 14

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 108.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_036794a :
    walk (seed 6) (evaluate true 6) 3 0x100100100000 0xa497630 = true := by
  decide +kernel

theorem testedD6_036794b :
    walk (seed 6) (evaluate true 6) 3 0x10100100000 0xb497630 = true := by
  decide +kernel

theorem testedD6_036795 :
    walk (seed 6) (evaluate true 6) 4 0x110100010000 0x597630 = true := by
  decide +kernel

theorem testedD6_036798 :
    walk (seed 6) (evaluate true 6) 4 0x110000110000 0x897630 = true := by
  decide +kernel

theorem testedD6_03679a :
    walk (seed 6) (evaluate true 6) 4 0x100100110000 0xa97630 = true := by
  decide +kernel

theorem testedD6_03679b :
    walk (seed 6) (evaluate true 6) 4 0x10100110000 0xb97630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
