module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 10

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 36.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD9_0 :
    walk (seed 9) (evaluate true 9) 9 0x720 0x0 = true := by
  decide +kernel

theorem entireD9 : checkAll true 9 = true :=
  testedD9_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
