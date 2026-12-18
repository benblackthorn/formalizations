module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 6, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 540.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC5_03367 :
    walk (seed 5) (evaluate false 5) 5 0x100220000 0x76330 = true := by
  decide +kernel

theorem testedC5_03368 :
    walk (seed 5) (evaluate false 5) 5 0x10220000 0x86330 = true := by
  decide +kernel

theorem testedC5_0343 :
    walk (seed 5) (evaluate false 5) 6 0x111210000 0x3430 = true := by
  decide +kernel

theorem testedC5_0344 :
    walk (seed 5) (evaluate false 5) 6 0x111201000 0x4430 = true := by
  decide +kernel

theorem testedC5_0345 :
    walk (seed 5) (evaluate false 5) 6 0x111111000 0x5430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
