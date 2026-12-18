module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 18, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 360.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC17_0034 :
    walk (seed 17) (evaluate false 17) 6 0x111100002 0x4300 = true := by
  decide +kernel

theorem testedC17_0035 :
    walk (seed 17) (evaluate false 17) 6 0x111010002 0x5300 = true := by
  decide +kernel

theorem testedC17_00360 :
    walk (seed 17) (evaluate false 17) 5 0x110110001 0x6300 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
