module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 21

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 126.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_03569ba :
    walk (seed 6) (evaluate false 6) 3 0x110010000 0xab96530 = true := by
  decide +kernel

theorem testedC6_03645 :
    walk (seed 6) (evaluate false 6) 5 0x111110000000 0x54630 = true := by
  decide +kernel

theorem testedC6_03647 :
    walk (seed 6) (evaluate false 6) 5 0x111100100000 0x74630 = true := by
  decide +kernel

theorem testedC6_03648 :
    walk (seed 6) (evaluate false 6) 5 0x111010100000 0x84630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
