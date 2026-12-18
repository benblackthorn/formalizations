module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 6, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 840.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC5_03463 :
    walk (seed 5) (evaluate false 5) 5 0x110210000 0x36430 = true := by
  decide +kernel

theorem testedC5_03464 :
    walk (seed 5) (evaluate false 5) 5 0x110201000 0x46430 = true := by
  decide +kernel

theorem testedC5_03465 :
    walk (seed 5) (evaluate false 5) 5 0x110111000 0x56430 = true := by
  decide +kernel

theorem testedC5_03467 :
    walk (seed 5) (evaluate false 5) 5 0x100211000 0x76430 = true := by
  decide +kernel

theorem testedC5_03468 :
    walk (seed 5) (evaluate false 5) 5 0x10211000 0x86430 = true := by
  decide +kernel

theorem testedC5_0353 :
    walk (seed 5) (evaluate false 5) 6 0x111120000 0x3530 = true := by
  decide +kernel

theorem testedC5_0354 :
    walk (seed 5) (evaluate false 5) 6 0x111111000 0x4530 = true := by
  decide +kernel

theorem testedC5_0355 :
    walk (seed 5) (evaluate false 5) 6 0x111021000 0x5530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
