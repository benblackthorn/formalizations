module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 22

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 240.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_03649 :
    walk (seed 6) (evaluate false 6) 5 0x110110100000 0x94630 = true := by
  decide +kernel

theorem testedC6_03654 :
    walk (seed 6) (evaluate false 6) 5 0x111110000000 0x45630 = true := by
  decide +kernel

theorem testedC6_03657 :
    walk (seed 6) (evaluate false 6) 5 0x111100010000 0x75630 = true := by
  decide +kernel

theorem testedC6_03658 :
    walk (seed 6) (evaluate false 6) 5 0x111010010000 0x85630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
