module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 4, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1520.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD3_100 :
    walk (seed 3) (evaluate true 3) 7 0x111111100 0x1 = true := by
  decide +kernel

theorem testedD3_102 :
    walk (seed 3) (evaluate true 3) 7 0x111111001 0x201 = true := by
  decide +kernel

theorem testedD3_1030 :
    walk (seed 3) (evaluate true 3) 6 0x111110100 0x301 = true := by
  decide +kernel

theorem testedD3_1032 :
    walk (seed 3) (evaluate true 3) 6 0x111110001 0x2301 = true := by
  decide +kernel

theorem testedD3_1034 :
    walk (seed 3) (evaluate true 3) 6 0x111100101 0x4301 = true := by
  decide +kernel

theorem testedD3_1035 :
    walk (seed 3) (evaluate true 3) 6 0x111010101 0x5301 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
