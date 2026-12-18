module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 15

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 504.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD14_1 :
    walk (seed 14) (evaluate true 14) 9 0x116100 0x1 = true := by
  decide +kernel

theorem entireD14 : checkAll true 14 = true :=
  testedD14_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
