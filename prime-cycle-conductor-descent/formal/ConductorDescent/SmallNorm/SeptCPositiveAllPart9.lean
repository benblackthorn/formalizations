module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 9

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 18.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_034698a :
    walk (seed 6) (evaluate false 6) 3 0x100010100000 0xa896430 = true := by
  decide +kernel

theorem testedC6_034698b :
    walk (seed 6) (evaluate false 6) 3 0x10010100000 0xb896430 = true := by
  decide +kernel

theorem testedC6_03469a5 :
    walk (seed 6) (evaluate false 6) 3 0x100110000000 0x5a96430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
