module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 4, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 240.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC3_10326 :
    walk (seed 3) (evaluate false 3) 5 0x110110001 0x62301 = true := by
  decide +kernel

theorem testedC3_10340 :
    walk (seed 3) (evaluate false 3) 5 0x111100100 0x4301 = true := by
  decide +kernel

theorem testedC3_10342 :
    walk (seed 3) (evaluate false 3) 5 0x111100001 0x24301 = true := by
  decide +kernel

theorem testedC3_10345 :
    walk (seed 3) (evaluate false 3) 5 0x111000101 0x54301 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
