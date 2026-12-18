module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 15

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 70.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_035679a :
    walk (seed 6) (evaluate false 6) 3 0x100100010000 0xa976530 = true := by
  decide +kernel

theorem testedC6_035679b :
    walk (seed 6) (evaluate false 6) 3 0x10100010000 0xb976530 = true := by
  decide +kernel

theorem testedC6_03568 :
    walk (seed 6) (evaluate false 6) 5 0x111010010000 0x86530 = true := by
  decide +kernel

theorem testedC6_0356947 :
    walk (seed 6) (evaluate false 6) 3 0x110100000000 0x7496530 = true := by
  decide +kernel

theorem testedC6_0356948 :
    walk (seed 6) (evaluate false 6) 3 0x110010000000 0x8496530 = true := by
  decide +kernel

theorem testedC6_035694a :
    walk (seed 6) (evaluate false 6) 3 0x100110000000 0xa496530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
