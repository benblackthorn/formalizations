module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 2, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 2100.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD1_100 :
    walk (seed 1) (evaluate true 1) 7 0x111211 0x1 = true := by
  decide +kernel

theorem testedD1_101 :
    walk (seed 1) (evaluate true 1) 7 0x111202 0x101 = true := by
  decide +kernel

theorem testedD1_102 :
    walk (seed 1) (evaluate true 1) 7 0x111112 0x201 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
