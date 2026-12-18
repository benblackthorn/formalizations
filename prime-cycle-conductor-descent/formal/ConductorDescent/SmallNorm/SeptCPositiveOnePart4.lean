module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 2, part 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 3360.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC1_11 :
    walk (seed 1) (evaluate false 1) 8 0x111203 0x11 = true := by
  decide +kernel

theorem testedC1_120 :
    walk (seed 1) (evaluate false 1) 7 0x111112 0x21 = true := by
  decide +kernel

theorem testedC1_121 :
    walk (seed 1) (evaluate false 1) 7 0x111103 0x121 = true := by
  decide +kernel

theorem testedC1_122 :
    walk (seed 1) (evaluate false 1) 7 0x111013 0x221 = true := by
  decide +kernel

theorem testedC1_123 :
    walk (seed 1) (evaluate false 1) 7 0x110113 0x321 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
