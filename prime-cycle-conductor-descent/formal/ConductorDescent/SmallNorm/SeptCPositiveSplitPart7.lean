module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 4, part 7

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1000.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC3_10368 :
    walk (seed 3) (evaluate false 3) 5 0x10110101 0x86301 = true := by
  decide +kernel

theorem testedC3_120 :
    walk (seed 3) (evaluate false 3) 7 0x111111001 0x21 = true := by
  decide +kernel

theorem testedC3_1230 :
    walk (seed 3) (evaluate false 3) 6 0x111110001 0x321 = true := by
  decide +kernel

theorem testedC3_1234 :
    walk (seed 3) (evaluate false 3) 6 0x111100002 0x4321 = true := by
  decide +kernel

theorem testedC3_1235 :
    walk (seed 3) (evaluate false 3) 6 0x111010002 0x5321 = true := by
  decide +kernel

theorem testedC3_12360 :
    walk (seed 3) (evaluate false 3) 5 0x110110001 0x6321 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
