module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 31

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 24.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_036795a :
    walk (seed 6) (evaluate false 6) 3 0x100100010000 0xa597630 = true := by
  decide +kernel

theorem testedC6_036795b :
    walk (seed 6) (evaluate false 6) 3 0x10100010000 0xb597630 = true := by
  decide +kernel

theorem testedC6_0367984 :
    walk (seed 6) (evaluate false 6) 3 0x110000100000 0x4897630 = true := by
  decide +kernel

theorem testedC6_0367985 :
    walk (seed 6) (evaluate false 6) 3 0x110000010000 0x5897630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
