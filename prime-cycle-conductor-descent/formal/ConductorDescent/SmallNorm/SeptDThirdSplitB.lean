module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 13

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 168.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD12_1 :
    walk (seed 12) (evaluate true 12) 9 0x111600 0x1 = true := by
  decide +kernel

theorem entireD12 : checkAll true 12 = true :=
  testedD12_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
