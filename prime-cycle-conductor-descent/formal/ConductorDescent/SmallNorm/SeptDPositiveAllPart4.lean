module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 7, part 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 160.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_0354 :
    walk (seed 6) (evaluate true 6) 6 0x111111000000 0x4530 = true := by
  decide +kernel

theorem testedD6_03564 :
    walk (seed 6) (evaluate true 6) 5 0x111110000000 0x46530 = true := by
  decide +kernel

theorem testedD6_03567 :
    walk (seed 6) (evaluate true 6) 5 0x111100010000 0x76530 = true := by
  decide +kernel

theorem testedD6_03568 :
    walk (seed 6) (evaluate true 6) 5 0x111010010000 0x86530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
