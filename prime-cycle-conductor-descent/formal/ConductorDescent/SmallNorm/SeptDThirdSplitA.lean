module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 12

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 168.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD11_2 :
    walk (seed 11) (evaluate true 11) 9 0x111060 0x2 = true := by
  decide +kernel

theorem entireD11 : checkAll true 11 = true :=
  testedD11_2

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
