module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 2, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1620.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC1_101 :
    walk (seed 1) (evaluate false 1) 7 0x111202 0x101 = true := by
  decide +kernel

theorem testedC1_1020 :
    walk (seed 1) (evaluate false 1) 6 0x111111 0x201 = true := by
  decide +kernel

theorem testedC1_1021 :
    walk (seed 1) (evaluate false 1) 6 0x111102 0x1201 = true := by
  decide +kernel

theorem testedC1_1022 :
    walk (seed 1) (evaluate false 1) 6 0x111012 0x2201 = true := by
  decide +kernel

theorem testedC1_1023 :
    walk (seed 1) (evaluate false 1) 6 0x110112 0x3201 = true := by
  decide +kernel

theorem testedC1_1030 :
    walk (seed 1) (evaluate false 1) 6 0x110211 0x301 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
