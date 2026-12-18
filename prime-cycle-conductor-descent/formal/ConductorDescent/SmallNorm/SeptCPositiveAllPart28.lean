module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 7, part 28

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 90.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_036749a8 :
    walk (seed 6) (evaluate false 6) 2 0x100000100000 0x8a947630 = true := by
  decide +kernel

theorem testedC6_036749ab :
    walk (seed 6) (evaluate false 6) 2 0x100100000 0xba947630 = true := by
  decide +kernel

theorem testedC6_036749b :
    walk (seed 6) (evaluate false 6) 3 0x10100100000 0xb947630 = true := by
  decide +kernel

theorem testedC6_03675 :
    walk (seed 6) (evaluate false 6) 5 0x111100010000 0x57630 = true := by
  decide +kernel

theorem testedC6_03678 :
    walk (seed 6) (evaluate false 6) 5 0x111000110000 0x87630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
