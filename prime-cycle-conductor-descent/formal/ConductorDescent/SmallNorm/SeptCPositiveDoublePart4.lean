module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 3, part 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 2520.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC2_134 :
    walk (seed 2) (evaluate false 2) 7 0x211102 0x431 = true := by
  decide +kernel

theorem testedC2_135 :
    walk (seed 2) (evaluate false 2) 7 0x121102 0x531 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
