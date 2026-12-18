module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 25

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 5.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_03674859b :
    walk (seed 6) (evaluate false 6) 1 0x10000000000 0xb95847630 = true := by
  decide +kernel

theorem testedC6_03674895 :
    walk (seed 6) (evaluate false 6) 2 0x110000000000 0x59847630 = true := by
  decide +kernel

theorem testedC6_0367489a5 :
    walk (seed 6) (evaluate false 6) 1 0x100000000000 0x5a9847630 = true := by
  decide +kernel

theorem testedC6_0367489ab :
    walk (seed 6) (evaluate false 6) 1 0x100000 0xba9847630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
