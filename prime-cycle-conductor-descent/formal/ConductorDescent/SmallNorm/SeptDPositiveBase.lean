module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1260.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD0_1 :
    walk (seed 0) (evaluate true 0) 9 0x324 0x1 = true := by
  decide +kernel

theorem entireD0 : checkAll true 0 = true :=
  testedD0_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
