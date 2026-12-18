module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 3, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 720.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC2_1034 :
    walk (seed 2) (evaluate false 2) 6 0x211101 0x4301 = true := by
  decide +kernel

theorem testedC2_1035 :
    walk (seed 2) (evaluate false 2) 6 0x121101 0x5301 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
