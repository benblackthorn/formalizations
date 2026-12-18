module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 6

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 24.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_0346957 :
    walk (seed 6) (evaluate false 6) 3 0x110100000000 0x7596430 = true := by
  decide +kernel

theorem testedC6_0346958 :
    walk (seed 6) (evaluate false 6) 3 0x110010000000 0x8596430 = true := by
  decide +kernel

theorem testedC6_034695a :
    walk (seed 6) (evaluate false 6) 3 0x100110000000 0xa596430 = true := by
  decide +kernel

theorem testedC6_034695b :
    walk (seed 6) (evaluate false 6) 3 0x10110000000 0xb596430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
