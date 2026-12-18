module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 2, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 2380.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD1_103 :
    walk (seed 1) (evaluate true 1) 7 0x110212 0x301 = true := by
  decide +kernel

theorem testedD1_11 :
    walk (seed 1) (evaluate true 1) 8 0x111203 0x11 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
