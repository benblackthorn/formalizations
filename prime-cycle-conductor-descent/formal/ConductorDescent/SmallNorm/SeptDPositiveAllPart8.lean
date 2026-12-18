module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 7, part 8

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 123.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_03659 :
    walk (seed 6) (evaluate true 6) 5 0x110110010000 0x95630 = true := by
  decide +kernel

theorem testedD6_0367458 :
    walk (seed 6) (evaluate true 6) 3 0x111000000000 0x8547630 = true := by
  decide +kernel

theorem testedD6_03674598a :
    walk (seed 6) (evaluate true 6) 1 0x100000000000 0xa89547630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
