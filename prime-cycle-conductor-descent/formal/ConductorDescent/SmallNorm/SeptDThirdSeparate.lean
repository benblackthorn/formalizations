module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 16

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1008.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD15_1 :
    walk (seed 15) (evaluate true 15) 9 0x111005100 0x1 = true := by
  decide +kernel

theorem entireD15 : checkAll true 15 = true :=
  testedD15_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
