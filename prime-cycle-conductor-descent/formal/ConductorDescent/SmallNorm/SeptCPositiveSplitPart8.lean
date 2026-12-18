module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 4, part 8

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1920.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC3_12364 :
    walk (seed 3) (evaluate false 3) 5 0x110100002 0x46321 = true := by
  decide +kernel

theorem testedC3_12365 :
    walk (seed 3) (evaluate false 3) 5 0x110010002 0x56321 = true := by
  decide +kernel

theorem testedC3_12367 :
    walk (seed 3) (evaluate false 3) 5 0x100110002 0x76321 = true := by
  decide +kernel

theorem testedC3_12368 :
    walk (seed 3) (evaluate false 3) 5 0x10110002 0x86321 = true := by
  decide +kernel

theorem testedC3_130 :
    walk (seed 3) (evaluate false 3) 7 0x111110101 0x31 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
