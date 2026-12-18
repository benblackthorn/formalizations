module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 3, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 3780.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD2_132 :
    walk (seed 2) (evaluate true 2) 7 0x221002 0x231 = true := by
  decide +kernel

theorem testedD2_133 :
    walk (seed 2) (evaluate true 2) 7 0x220102 0x331 = true := by
  decide +kernel

theorem testedD2_134 :
    walk (seed 2) (evaluate true 2) 7 0x211102 0x431 = true := by
  decide +kernel

theorem testedD2_135 :
    walk (seed 2) (evaluate true 2) 7 0x121102 0x531 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
