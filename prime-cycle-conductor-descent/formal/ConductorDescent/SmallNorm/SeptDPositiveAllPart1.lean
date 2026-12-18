module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 7, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 120.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_0345 :
    walk (seed 6) (evaluate true 6) 6 0x111111000000 0x5430 = true := by
  decide +kernel

theorem testedD6_03465 :
    walk (seed 6) (evaluate true 6) 5 0x111110000000 0x56430 = true := by
  decide +kernel

theorem testedD6_034675 :
    walk (seed 6) (evaluate true 6) 4 0x111100000000 0x576430 = true := by
  decide +kernel

theorem testedD6_034678 :
    walk (seed 6) (evaluate true 6) 4 0x111000100000 0x876430 = true := by
  decide +kernel

theorem testedD6_034679 :
    walk (seed 6) (evaluate true 6) 4 0x110100100000 0x976430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
