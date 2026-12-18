module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 7, part 13

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 6.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_03679485 :
    walk (seed 6) (evaluate true 6) 2 0x110000000000 0x58497630 = true := by
  decide +kernel

theorem testedD6_0367948a :
    walk (seed 6) (evaluate true 6) 2 0x100000100000 0xa8497630 = true := by
  decide +kernel

theorem testedD6_0367948b5 :
    walk (seed 6) (evaluate true 6) 1 0x10000000000 0x5b8497630 = true := by
  decide +kernel

theorem testedD6_0367948ba5 :
    walk (seed 6) (evaluate true 6) 0 0x0 0x5ab8497630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
