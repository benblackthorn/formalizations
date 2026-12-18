module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 2, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 840.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC1_1000 :
    walk (seed 1) (evaluate false 1) 6 0x111210 0x1 = true := by
  decide +kernel

theorem testedC1_1001 :
    walk (seed 1) (evaluate false 1) 6 0x111201 0x1001 = true := by
  decide +kernel

theorem testedC1_1002 :
    walk (seed 1) (evaluate false 1) 6 0x111111 0x2001 = true := by
  decide +kernel

theorem testedC1_1003 :
    walk (seed 1) (evaluate false 1) 6 0x110211 0x3001 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
