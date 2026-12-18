module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 29

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 18.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_0367945 :
    walk (seed 6) (evaluate false 6) 3 0x110100000000 0x5497630 = true := by
  decide +kernel

theorem testedC6_03679485 :
    walk (seed 6) (evaluate false 6) 2 0x110000000000 0x58497630 = true := by
  decide +kernel

theorem testedC6_0367948a :
    walk (seed 6) (evaluate false 6) 2 0x100000100000 0xa8497630 = true := by
  decide +kernel

theorem testedC6_0367948b :
    walk (seed 6) (evaluate false 6) 2 0x10000100000 0xb8497630 = true := by
  decide +kernel

theorem testedC6_036794a :
    walk (seed 6) (evaluate false 6) 3 0x100100100000 0xa497630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
