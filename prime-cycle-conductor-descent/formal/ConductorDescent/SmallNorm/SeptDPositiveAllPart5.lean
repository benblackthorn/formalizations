module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 7, part 5

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 18.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_0356947 :
    walk (seed 6) (evaluate true 6) 3 0x110100000000 0x7496530 = true := by
  decide +kernel

theorem testedD6_0356948 :
    walk (seed 6) (evaluate true 6) 3 0x110010000000 0x8496530 = true := by
  decide +kernel

theorem testedD6_035694a :
    walk (seed 6) (evaluate true 6) 3 0x100110000000 0xa496530 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
