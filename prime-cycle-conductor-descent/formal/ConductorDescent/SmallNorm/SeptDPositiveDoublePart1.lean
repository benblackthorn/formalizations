module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 3, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 3780.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD2_100 :
    walk (seed 2) (evaluate true 2) 7 0x222100 0x1 = true := by
  decide +kernel

theorem testedD2_102 :
    walk (seed 2) (evaluate true 2) 7 0x222001 0x201 = true := by
  decide +kernel

theorem testedD2_103 :
    walk (seed 2) (evaluate true 2) 7 0x221101 0x301 = true := by
  decide +kernel

theorem testedD2_12 :
    walk (seed 2) (evaluate true 2) 8 0x222002 0x21 = true := by
  decide +kernel

theorem testedD2_130 :
    walk (seed 2) (evaluate true 2) 7 0x221101 0x31 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
