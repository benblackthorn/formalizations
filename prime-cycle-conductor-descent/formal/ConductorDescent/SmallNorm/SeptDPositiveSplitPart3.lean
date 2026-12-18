module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 4, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 4200.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD3_130 :
    walk (seed 3) (evaluate true 3) 7 0x111110101 0x31 = true := by
  decide +kernel

theorem testedD3_132 :
    walk (seed 3) (evaluate true 3) 7 0x111110002 0x231 = true := by
  decide +kernel

theorem testedD3_134 :
    walk (seed 3) (evaluate true 3) 7 0x111100102 0x431 = true := by
  decide +kernel

theorem testedD3_135 :
    walk (seed 3) (evaluate true 3) 7 0x111010102 0x531 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
