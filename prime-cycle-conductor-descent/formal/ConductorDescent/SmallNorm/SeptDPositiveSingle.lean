module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 5

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 560.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD4_0 :
    walk (seed 4) (evaluate true 4) 9 0x333000 0x0 = true := by
  decide +kernel

theorem entireD4 : checkAll true 4 = true :=
  testedD4_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
