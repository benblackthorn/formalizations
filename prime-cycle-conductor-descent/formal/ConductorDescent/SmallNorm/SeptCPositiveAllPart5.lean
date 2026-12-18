module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 5

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 40.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_034685 :
    walk (seed 6) (evaluate false 6) 4 0x111010000000 0x586430 = true := by
  decide +kernel

theorem testedC6_034687 :
    walk (seed 6) (evaluate false 6) 4 0x111000100000 0x786430 = true := by
  decide +kernel

theorem testedC6_0346895 :
    walk (seed 6) (evaluate false 6) 3 0x110010000000 0x5986430 = true := by
  decide +kernel

theorem testedC6_0346897 :
    walk (seed 6) (evaluate false 6) 3 0x110000100000 0x7986430 = true := by
  decide +kernel

theorem testedC6_034689a :
    walk (seed 6) (evaluate false 6) 3 0x100010100000 0xa986430 = true := by
  decide +kernel

theorem testedC6_034689b :
    walk (seed 6) (evaluate false 6) 3 0x10010100000 0xb986430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
