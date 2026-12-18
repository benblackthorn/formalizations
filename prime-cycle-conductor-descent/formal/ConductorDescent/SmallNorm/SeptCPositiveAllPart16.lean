module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 16

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 24.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_035694b :
    walk (seed 6) (evaluate false 6) 3 0x10110000000 0xb496530 = true := by
  decide +kernel

theorem testedC6_0356974 :
    walk (seed 6) (evaluate false 6) 3 0x110100000000 0x4796530 = true := by
  decide +kernel

theorem testedC6_0356978 :
    walk (seed 6) (evaluate false 6) 3 0x110000010000 0x8796530 = true := by
  decide +kernel

theorem testedC6_035697a :
    walk (seed 6) (evaluate false 6) 3 0x100100010000 0xa796530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
