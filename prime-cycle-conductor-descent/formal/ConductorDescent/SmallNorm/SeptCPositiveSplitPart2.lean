module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 4, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 560.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC3_10234 :
    walk (seed 3) (evaluate false 3) 5 0x111100001 0x43201 = true := by
  decide +kernel

theorem testedC3_10235 :
    walk (seed 3) (evaluate false 3) 5 0x111010001 0x53201 = true := by
  decide +kernel

theorem testedC3_10236 :
    walk (seed 3) (evaluate false 3) 5 0x110110001 0x63201 = true := by
  decide +kernel

theorem testedC3_1030 :
    walk (seed 3) (evaluate false 3) 6 0x111110100 0x301 = true := by
  decide +kernel

theorem testedC3_10320 :
    walk (seed 3) (evaluate false 3) 5 0x111110000 0x2301 = true := by
  decide +kernel

theorem testedC3_10324 :
    walk (seed 3) (evaluate false 3) 5 0x111100001 0x42301 = true := by
  decide +kernel

theorem testedC3_10325 :
    walk (seed 3) (evaluate false 3) 5 0x111010001 0x52301 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
