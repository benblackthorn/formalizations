module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 3, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 960.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC2_100 :
    walk (seed 2) (evaluate false 2) 7 0x222100 0x1 = true := by
  decide +kernel

theorem testedC2_102 :
    walk (seed 2) (evaluate false 2) 7 0x222001 0x201 = true := by
  decide +kernel

theorem testedC2_1030 :
    walk (seed 2) (evaluate false 2) 6 0x221100 0x301 = true := by
  decide +kernel

theorem testedC2_1032 :
    walk (seed 2) (evaluate false 2) 6 0x221001 0x2301 = true := by
  decide +kernel

theorem testedC2_1033 :
    walk (seed 2) (evaluate false 2) 6 0x220101 0x3301 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
