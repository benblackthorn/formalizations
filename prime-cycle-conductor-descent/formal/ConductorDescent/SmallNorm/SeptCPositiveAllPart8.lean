module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 8

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 12.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_0346985 :
    walk (seed 6) (evaluate false 6) 3 0x110010000000 0x5896430 = true := by
  decide +kernel

theorem testedC6_03469875 :
    walk (seed 6) (evaluate false 6) 2 0x110000000000 0x57896430 = true := by
  decide +kernel

theorem testedC6_0346987a :
    walk (seed 6) (evaluate false 6) 2 0x100000100000 0xa7896430 = true := by
  decide +kernel

theorem testedC6_0346987b :
    walk (seed 6) (evaluate false 6) 2 0x10000100000 0xb7896430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
