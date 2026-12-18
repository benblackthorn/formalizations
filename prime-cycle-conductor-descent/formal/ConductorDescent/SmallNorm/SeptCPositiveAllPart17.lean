module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 17

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 18.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_035697b :
    walk (seed 6) (evaluate false 6) 3 0x10100010000 0xb796530 = true := by
  decide +kernel

theorem testedC6_0356984 :
    walk (seed 6) (evaluate false 6) 3 0x110010000000 0x4896530 = true := by
  decide +kernel

theorem testedC6_0356987 :
    walk (seed 6) (evaluate false 6) 3 0x110000010000 0x7896530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
