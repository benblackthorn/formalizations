module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 3, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 3360.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC2_12 :
    walk (seed 2) (evaluate false 2) 8 0x222002 0x21 = true := by
  decide +kernel

theorem testedC2_130 :
    walk (seed 2) (evaluate false 2) 7 0x221101 0x31 = true := by
  decide +kernel

theorem testedC2_132 :
    walk (seed 2) (evaluate false 2) 7 0x221002 0x231 = true := by
  decide +kernel

theorem testedC2_133 :
    walk (seed 2) (evaluate false 2) 7 0x220102 0x331 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
