module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 2, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 5180.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD1_12 :
    walk (seed 1) (evaluate true 1) 8 0x111113 0x21 = true := by
  decide +kernel

theorem testedD1_130 :
    walk (seed 1) (evaluate true 1) 7 0x110212 0x31 = true := by
  decide +kernel

theorem testedD1_131 :
    walk (seed 1) (evaluate true 1) 7 0x110203 0x131 = true := by
  decide +kernel

theorem testedD1_132 :
    walk (seed 1) (evaluate true 1) 7 0x110113 0x231 = true := by
  decide +kernel

theorem testedD1_134 :
    walk (seed 1) (evaluate true 1) 7 0x100213 0x431 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
