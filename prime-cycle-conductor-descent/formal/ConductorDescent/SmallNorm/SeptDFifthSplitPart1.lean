module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 18, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 2240.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD17_000 :
    walk (seed 17) (evaluate true 17) 7 0x111111001 0x0 = true := by
  decide +kernel

theorem testedD17_0030 :
    walk (seed 17) (evaluate true 17) 6 0x111110001 0x300 = true := by
  decide +kernel

theorem testedD17_0034 :
    walk (seed 17) (evaluate true 17) 6 0x111100002 0x4300 = true := by
  decide +kernel

theorem testedD17_0035 :
    walk (seed 17) (evaluate true 17) 6 0x111010002 0x5300 = true := by
  decide +kernel

theorem testedD17_0036 :
    walk (seed 17) (evaluate true 17) 6 0x110110002 0x6300 = true := by
  decide +kernel

theorem testedD17_030 :
    walk (seed 17) (evaluate true 17) 7 0x111110002 0x30 = true := by
  decide +kernel

theorem testedD17_034 :
    walk (seed 17) (evaluate true 17) 7 0x111100003 0x430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
