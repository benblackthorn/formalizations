module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 7, part 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 108.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_034695a :
    walk (seed 6) (evaluate true 6) 3 0x100110000000 0xa596430 = true := by
  decide +kernel

theorem testedD6_034695b :
    walk (seed 6) (evaluate true 6) 3 0x10110000000 0xb596430 = true := by
  decide +kernel

theorem testedD6_034697 :
    walk (seed 6) (evaluate true 6) 4 0x110100100000 0x796430 = true := by
  decide +kernel

theorem testedD6_034698 :
    walk (seed 6) (evaluate true 6) 4 0x110010100000 0x896430 = true := by
  decide +kernel

theorem testedD6_03469a :
    walk (seed 6) (evaluate true 6) 4 0x100110100000 0xa96430 = true := by
  decide +kernel

theorem testedD6_03469b :
    walk (seed 6) (evaluate true 6) 4 0x10110100000 0xb96430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
