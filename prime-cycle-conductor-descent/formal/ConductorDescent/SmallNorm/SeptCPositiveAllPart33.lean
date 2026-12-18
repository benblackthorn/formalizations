module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 33

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 18.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_03679a8 :
    walk (seed 6) (evaluate false 6) 3 0x100000110000 0x8a97630 = true := by
  decide +kernel

theorem testedC6_03679ab :
    walk (seed 6) (evaluate false 6) 3 0x100110000 0xba97630 = true := by
  decide +kernel

theorem testedC6_03679b4 :
    walk (seed 6) (evaluate false 6) 3 0x10100100000 0x4b97630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
