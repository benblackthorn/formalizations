module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 36

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 240.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_03694 :
    walk (seed 6) (evaluate false 6) 5 0x110110100000 0x49630 = true := by
  decide +kernel

theorem testedC6_03695 :
    walk (seed 6) (evaluate false 6) 5 0x110110010000 0x59630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
