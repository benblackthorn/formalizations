module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 35

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 240.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_03684 :
    walk (seed 6) (evaluate false 6) 5 0x111010100000 0x48630 = true := by
  decide +kernel

theorem testedC6_03685 :
    walk (seed 6) (evaluate false 6) 5 0x111010010000 0x58630 = true := by
  decide +kernel

theorem testedC6_03687 :
    walk (seed 6) (evaluate false 6) 5 0x111000110000 0x78630 = true := by
  decide +kernel

theorem testedC6_03689 :
    walk (seed 6) (evaluate false 6) 5 0x110010110000 0x98630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
