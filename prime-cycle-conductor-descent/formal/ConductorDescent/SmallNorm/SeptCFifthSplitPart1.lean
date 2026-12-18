module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 18, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 520.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC17_0000 :
    walk (seed 17) (evaluate false 17) 6 0x111111000 0x0 = true := by
  decide +kernel

theorem testedC17_00030 :
    walk (seed 17) (evaluate false 17) 5 0x111110000 0x3000 = true := by
  decide +kernel

theorem testedC17_00034 :
    walk (seed 17) (evaluate false 17) 5 0x111100001 0x43000 = true := by
  decide +kernel

theorem testedC17_00035 :
    walk (seed 17) (evaluate false 17) 5 0x111010001 0x53000 = true := by
  decide +kernel

theorem testedC17_00036 :
    walk (seed 17) (evaluate false 17) 5 0x110110001 0x63000 = true := by
  decide +kernel

theorem testedC17_0030 :
    walk (seed 17) (evaluate false 17) 6 0x111110001 0x300 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
