module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 19

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 18.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_03569a7 :
    walk (seed 6) (evaluate false 6) 3 0x100100010000 0x7a96530 = true := by
  decide +kernel

theorem testedC6_03569a8 :
    walk (seed 6) (evaluate false 6) 3 0x100010010000 0x8a96530 = true := by
  decide +kernel

theorem testedC6_03569ab :
    walk (seed 6) (evaluate false 6) 3 0x110010000 0xba96530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
