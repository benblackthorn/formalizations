module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 12

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 16.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_035467 :
    walk (seed 6) (evaluate false 6) 4 0x111100000000 0x764530 = true := by
  decide +kernel

theorem testedC6_0354687 :
    walk (seed 6) (evaluate false 6) 3 0x111000000000 0x7864530 = true := by
  decide +kernel

theorem testedC6_0354689 :
    walk (seed 6) (evaluate false 6) 3 0x110010000000 0x9864530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
