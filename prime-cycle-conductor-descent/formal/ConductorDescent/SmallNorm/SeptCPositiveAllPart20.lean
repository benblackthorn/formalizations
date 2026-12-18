module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 20

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 18.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_03569b4 :
    walk (seed 6) (evaluate false 6) 3 0x10110000000 0x4b96530 = true := by
  decide +kernel

theorem testedC6_03569b7 :
    walk (seed 6) (evaluate false 6) 3 0x10100010000 0x7b96530 = true := by
  decide +kernel

theorem testedC6_03569b8 :
    walk (seed 6) (evaluate false 6) 3 0x10010010000 0x8b96530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
