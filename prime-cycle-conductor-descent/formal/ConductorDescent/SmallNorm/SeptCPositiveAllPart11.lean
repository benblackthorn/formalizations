module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 11

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 24.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_03469b5 :
    walk (seed 6) (evaluate false 6) 3 0x10110000000 0x5b96430 = true := by
  decide +kernel

theorem testedC6_03469b7 :
    walk (seed 6) (evaluate false 6) 3 0x10100100000 0x7b96430 = true := by
  decide +kernel

theorem testedC6_03469b8 :
    walk (seed 6) (evaluate false 6) 3 0x10010100000 0x8b96430 = true := by
  decide +kernel

theorem testedC6_03469ba :
    walk (seed 6) (evaluate false 6) 3 0x110100000 0xab96430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
