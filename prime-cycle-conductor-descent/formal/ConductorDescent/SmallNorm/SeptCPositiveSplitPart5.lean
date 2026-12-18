module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 4, part 5

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 360.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC3_10360 :
    walk (seed 3) (evaluate false 3) 5 0x110110100 0x6301 = true := by
  decide +kernel

theorem testedC3_10362 :
    walk (seed 3) (evaluate false 3) 5 0x110110001 0x26301 = true := by
  decide +kernel

theorem testedC3_10364 :
    walk (seed 3) (evaluate false 3) 5 0x110100101 0x46301 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
