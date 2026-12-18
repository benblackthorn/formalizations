module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 9

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 36.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD8_0 :
    walk (seed 8) (evaluate true 8) 9 0x270 0x0 = true := by
  decide +kernel

theorem entireD8 : checkAll true 8 = true :=
  testedD8_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
