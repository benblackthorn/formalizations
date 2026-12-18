module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 14

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 68.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_03564 :
    walk (seed 6) (evaluate false 6) 5 0x111110000000 0x46530 = true := by
  decide +kernel

theorem testedC6_035674 :
    walk (seed 6) (evaluate false 6) 4 0x111100000000 0x476530 = true := by
  decide +kernel

theorem testedC6_035678 :
    walk (seed 6) (evaluate false 6) 4 0x111000010000 0x876530 = true := by
  decide +kernel

theorem testedC6_0356794 :
    walk (seed 6) (evaluate false 6) 3 0x110100000000 0x4976530 = true := by
  decide +kernel

theorem testedC6_0356798 :
    walk (seed 6) (evaluate false 6) 3 0x110000010000 0x8976530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
