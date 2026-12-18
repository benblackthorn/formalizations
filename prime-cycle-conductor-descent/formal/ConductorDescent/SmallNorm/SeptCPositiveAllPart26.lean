module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 26

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 10.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_0367489b :
    walk (seed 6) (evaluate false 6) 2 0x10000100000 0xb9847630 = true := by
  decide +kernel

theorem testedC6_03674958 :
    walk (seed 6) (evaluate false 6) 2 0x110000000000 0x85947630 = true := by
  decide +kernel

theorem testedC6_0367495a :
    walk (seed 6) (evaluate false 6) 2 0x100100000000 0xa5947630 = true := by
  decide +kernel

theorem testedC6_0367495b :
    walk (seed 6) (evaluate false 6) 2 0x10100000000 0xb5947630 = true := by
  decide +kernel

theorem testedC6_03674985 :
    walk (seed 6) (evaluate false 6) 2 0x110000000000 0x58947630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
