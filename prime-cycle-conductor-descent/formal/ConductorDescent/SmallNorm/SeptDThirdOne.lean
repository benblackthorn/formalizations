module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 11

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1008.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD10_1 :
    walk (seed 10) (evaluate true 10) 9 0x111105 0x1 = true := by
  decide +kernel

theorem entireD10 : checkAll true 10 = true :=
  testedD10_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
