module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 7, part 16

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 216.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_036947 :
    walk (seed 6) (evaluate true 6) 4 0x110100100000 0x749630 = true := by
  decide +kernel

theorem testedD6_036948 :
    walk (seed 6) (evaluate true 6) 4 0x110010100000 0x849630 = true := by
  decide +kernel

theorem testedD6_03694a :
    walk (seed 6) (evaluate true 6) 4 0x100110100000 0xa49630 = true := by
  decide +kernel

theorem testedD6_03694b :
    walk (seed 6) (evaluate true 6) 4 0x10110100000 0xb49630 = true := by
  decide +kernel

theorem testedD6_036954 :
    walk (seed 6) (evaluate true 6) 4 0x110110000000 0x459630 = true := by
  decide +kernel

theorem testedD6_036957 :
    walk (seed 6) (evaluate true 6) 4 0x110100010000 0x759630 = true := by
  decide +kernel

theorem testedD6_036958 :
    walk (seed 6) (evaluate true 6) 4 0x110010010000 0x859630 = true := by
  decide +kernel

theorem testedD6_03695a :
    walk (seed 6) (evaluate true 6) 4 0x100110010000 0xa59630 = true := by
  decide +kernel

theorem testedD6_03695b :
    walk (seed 6) (evaluate true 6) 4 0x10110010000 0xb59630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
