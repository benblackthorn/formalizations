module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 14

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 756.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD13_0 :
    walk (seed 13) (evaluate true 13) 9 0x5220 0x0 = true := by
  decide +kernel

theorem entireD13 : checkAll true 13 = true :=
  testedD13_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
