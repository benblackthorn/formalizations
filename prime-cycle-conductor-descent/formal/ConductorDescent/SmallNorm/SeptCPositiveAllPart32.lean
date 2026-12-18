module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 32

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 24.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_036798a :
    walk (seed 6) (evaluate false 6) 3 0x100000110000 0xa897630 = true := by
  decide +kernel

theorem testedC6_036798b :
    walk (seed 6) (evaluate false 6) 3 0x10000110000 0xb897630 = true := by
  decide +kernel

theorem testedC6_03679a4 :
    walk (seed 6) (evaluate false 6) 3 0x100100100000 0x4a97630 = true := by
  decide +kernel

theorem testedC6_03679a5 :
    walk (seed 6) (evaluate false 6) 3 0x100100010000 0x5a97630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
