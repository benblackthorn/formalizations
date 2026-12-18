module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 6, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 2100.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD5_035 :
    walk (seed 5) (evaluate true 5) 7 0x111121000 0x530 = true := by
  decide +kernel

theorem testedD5_036 :
    walk (seed 5) (evaluate true 5) 7 0x110221000 0x630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
