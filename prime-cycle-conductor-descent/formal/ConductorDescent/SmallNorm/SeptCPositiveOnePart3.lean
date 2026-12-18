module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 2, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 900.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC1_1031 :
    walk (seed 1) (evaluate false 1) 6 0x110202 0x1301 = true := by
  decide +kernel

theorem testedC1_1032 :
    walk (seed 1) (evaluate false 1) 6 0x110112 0x2301 = true := by
  decide +kernel

theorem testedC1_1034 :
    walk (seed 1) (evaluate false 1) 6 0x100212 0x4301 = true := by
  decide +kernel

theorem testedC1_1035 :
    walk (seed 1) (evaluate false 1) 6 0x10212 0x5301 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
