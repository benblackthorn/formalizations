module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 6, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 360.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC5_0334 :
    walk (seed 5) (evaluate false 5) 6 0x111210000 0x4330 = true := by
  decide +kernel

theorem testedC5_0335 :
    walk (seed 5) (evaluate false 5) 6 0x111120000 0x5330 = true := by
  decide +kernel

theorem testedC5_03364 :
    walk (seed 5) (evaluate false 5) 5 0x110210000 0x46330 = true := by
  decide +kernel

theorem testedC5_03365 :
    walk (seed 5) (evaluate false 5) 5 0x110120000 0x56330 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
