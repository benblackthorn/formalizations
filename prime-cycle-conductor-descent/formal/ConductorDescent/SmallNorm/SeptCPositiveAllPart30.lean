module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 30

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 18.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_036794b :
    walk (seed 6) (evaluate false 6) 3 0x10100100000 0xb497630 = true := by
  decide +kernel

theorem testedC6_0367954 :
    walk (seed 6) (evaluate false 6) 3 0x110100000000 0x4597630 = true := by
  decide +kernel

theorem testedC6_0367958 :
    walk (seed 6) (evaluate false 6) 3 0x110000010000 0x8597630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
