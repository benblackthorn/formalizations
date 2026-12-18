module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 2, part 5

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 3360.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC1_130 :
    walk (seed 1) (evaluate false 1) 7 0x110212 0x31 = true := by
  decide +kernel

theorem testedC1_131 :
    walk (seed 1) (evaluate false 1) 7 0x110203 0x131 = true := by
  decide +kernel

theorem testedC1_132 :
    walk (seed 1) (evaluate false 1) 7 0x110113 0x231 = true := by
  decide +kernel

theorem testedC1_134 :
    walk (seed 1) (evaluate false 1) 7 0x100213 0x431 = true := by
  decide +kernel

theorem testedC1_135 :
    walk (seed 1) (evaluate false 1) 7 0x10213 0x531 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
