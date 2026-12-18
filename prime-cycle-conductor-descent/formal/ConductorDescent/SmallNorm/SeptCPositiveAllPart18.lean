module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 18

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 18.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_035698a :
    walk (seed 6) (evaluate false 6) 3 0x100010010000 0xa896530 = true := by
  decide +kernel

theorem testedC6_035698b :
    walk (seed 6) (evaluate false 6) 3 0x10010010000 0xb896530 = true := by
  decide +kernel

theorem testedC6_03569a4 :
    walk (seed 6) (evaluate false 6) 3 0x100110000000 0x4a96530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
