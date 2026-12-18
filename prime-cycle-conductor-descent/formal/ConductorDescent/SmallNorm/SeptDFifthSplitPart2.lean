module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 18, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1120.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD17_035 :
    walk (seed 17) (evaluate true 17) 7 0x111010003 0x530 = true := by
  decide +kernel

theorem testedD17_036 :
    walk (seed 17) (evaluate true 17) 7 0x110110003 0x630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
