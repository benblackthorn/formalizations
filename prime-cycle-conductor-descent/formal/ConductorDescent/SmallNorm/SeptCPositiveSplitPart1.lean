module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 4, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 360.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC3_1002 :
    walk (seed 3) (evaluate false 3) 6 0x111111000 0x2001 = true := by
  decide +kernel

theorem testedC3_10032 :
    walk (seed 3) (evaluate false 3) 5 0x111110000 0x23001 = true := by
  decide +kernel

theorem testedC3_10034 :
    walk (seed 3) (evaluate false 3) 5 0x111100100 0x43001 = true := by
  decide +kernel

theorem testedC3_10035 :
    walk (seed 3) (evaluate false 3) 5 0x111010100 0x53001 = true := by
  decide +kernel

theorem testedC3_10036 :
    walk (seed 3) (evaluate false 3) 5 0x110110100 0x63001 = true := by
  decide +kernel

theorem testedC3_1020 :
    walk (seed 3) (evaluate false 3) 6 0x111111000 0x201 = true := by
  decide +kernel

theorem testedC3_10230 :
    walk (seed 3) (evaluate false 3) 5 0x111110000 0x3201 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
