module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 27

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 6.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_0367498a :
    walk (seed 6) (evaluate false 6) 2 0x100000100000 0xa8947630 = true := by
  decide +kernel

theorem testedC6_0367498b :
    walk (seed 6) (evaluate false 6) 2 0x10000100000 0xb8947630 = true := by
  decide +kernel

theorem testedC6_036749a5 :
    walk (seed 6) (evaluate false 6) 2 0x100100000000 0x5a947630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
