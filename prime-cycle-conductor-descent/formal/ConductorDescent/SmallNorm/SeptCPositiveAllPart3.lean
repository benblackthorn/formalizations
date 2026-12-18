module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 56.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_03465 :
    walk (seed 6) (evaluate false 6) 5 0x111110000000 0x56430 = true := by
  decide +kernel

theorem testedC6_034675 :
    walk (seed 6) (evaluate false 6) 4 0x111100000000 0x576430 = true := by
  decide +kernel

theorem testedC6_034678 :
    walk (seed 6) (evaluate false 6) 4 0x111000100000 0x876430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
