module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 16.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_034567 :
    walk (seed 6) (evaluate false 6) 4 0x111100000000 0x765430 = true := by
  decide +kernel

theorem testedC6_034568 :
    walk (seed 6) (evaluate false 6) 4 0x111010000000 0x865430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
