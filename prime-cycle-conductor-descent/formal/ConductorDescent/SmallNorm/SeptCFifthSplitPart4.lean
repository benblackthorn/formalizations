module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 18, part 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1400.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC17_034 :
    walk (seed 17) (evaluate false 17) 7 0x111100003 0x430 = true := by
  decide +kernel

theorem testedC17_035 :
    walk (seed 17) (evaluate false 17) 7 0x111010003 0x530 = true := by
  decide +kernel

theorem testedC17_036 :
    walk (seed 17) (evaluate false 17) 7 0x110110003 0x630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
