module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 34

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 18.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_03679b5 :
    walk (seed 6) (evaluate false 6) 3 0x10100010000 0x5b97630 = true := by
  decide +kernel

theorem testedC6_03679b8 :
    walk (seed 6) (evaluate false 6) 3 0x10000110000 0x8b97630 = true := by
  decide +kernel

theorem testedC6_03679ba4 :
    walk (seed 6) (evaluate false 6) 2 0x100100000 0x4ab97630 = true := by
  decide +kernel

theorem testedC6_03679ba5 :
    walk (seed 6) (evaluate false 6) 2 0x100010000 0x5ab97630 = true := by
  decide +kernel

theorem testedC6_03679ba8 :
    walk (seed 6) (evaluate false 6) 2 0x110000 0x8ab97630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
