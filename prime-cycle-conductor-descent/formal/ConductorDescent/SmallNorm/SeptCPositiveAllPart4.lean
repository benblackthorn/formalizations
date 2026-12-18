module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 24.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_0346795 :
    walk (seed 6) (evaluate false 6) 3 0x110100000000 0x5976430 = true := by
  decide +kernel

theorem testedC6_0346798 :
    walk (seed 6) (evaluate false 6) 3 0x110000100000 0x8976430 = true := by
  decide +kernel

theorem testedC6_034679a :
    walk (seed 6) (evaluate false 6) 3 0x100100100000 0xa976430 = true := by
  decide +kernel

theorem testedC6_034679b :
    walk (seed 6) (evaluate false 6) 3 0x10100100000 0xb976430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
