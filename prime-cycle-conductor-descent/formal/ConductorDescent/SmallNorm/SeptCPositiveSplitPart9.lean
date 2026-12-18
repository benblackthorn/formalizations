module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Cyclic time, projected inventory 4, part 9

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1680.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC3_132 :
    walk (seed 3) (evaluate false 3) 7 0x111110002 0x231 = true := by
  decide +kernel

theorem testedC3_1340 :
    walk (seed 3) (evaluate false 3) 6 0x111100101 0x431 = true := by
  decide +kernel

theorem testedC3_1342 :
    walk (seed 3) (evaluate false 3) 6 0x111100002 0x2431 = true := by
  decide +kernel

theorem testedC3_1345 :
    walk (seed 3) (evaluate false 3) 6 0x111000102 0x5431 = true := by
  decide +kernel

theorem testedC3_1346 :
    walk (seed 3) (evaluate false 3) 6 0x110100102 0x6431 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
