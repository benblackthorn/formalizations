module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 23

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 124.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_03659 :
    walk (seed 6) (evaluate false 6) 5 0x110110010000 0x95630 = true := by
  decide +kernel

theorem testedC6_0367458 :
    walk (seed 6) (evaluate false 6) 3 0x111000000000 0x8547630 = true := by
  decide +kernel

theorem testedC6_03674598 :
    walk (seed 6) (evaluate false 6) 2 0x110000000000 0x89547630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
