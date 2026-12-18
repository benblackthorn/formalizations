module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 6, part 5

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1950.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC5_03675 :
    walk (seed 5) (evaluate false 5) 5 0x100121000 0x57630 = true := by
  decide +kernel

theorem testedC5_03678 :
    walk (seed 5) (evaluate false 5) 5 0x221000 0x87630 = true := by
  decide +kernel

theorem testedC5_0368 :
    walk (seed 5) (evaluate false 5) 6 0x10221000 0x8630 = true := by
  decide +kernel

theorem testedC5_06 :
    walk (seed 5) (evaluate false 5) 8 0x110222000 0x60 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
