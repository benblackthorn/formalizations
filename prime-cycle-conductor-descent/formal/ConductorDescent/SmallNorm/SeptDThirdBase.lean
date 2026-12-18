module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 8

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 252.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD7_1 :
    walk (seed 7) (evaluate true 7) 9 0x216 0x1 = true := by
  decide +kernel

theorem entireD7 : checkAll true 7 = true :=
  testedD7_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
