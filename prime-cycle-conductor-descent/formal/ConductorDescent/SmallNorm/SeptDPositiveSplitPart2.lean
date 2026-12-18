module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 4, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1840.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD3_10360 :
    walk (seed 3) (evaluate true 3) 5 0x110110100 0x6301 = true := by
  decide +kernel

theorem testedD3_10362 :
    walk (seed 3) (evaluate true 3) 5 0x110110001 0x26301 = true := by
  decide +kernel

theorem testedD3_10364 :
    walk (seed 3) (evaluate true 3) 5 0x110100101 0x46301 = true := by
  decide +kernel

theorem testedD3_10365 :
    walk (seed 3) (evaluate true 3) 5 0x110010101 0x56301 = true := by
  decide +kernel

theorem testedD3_10367 :
    walk (seed 3) (evaluate true 3) 5 0x100110101 0x76301 = true := by
  decide +kernel

theorem testedD3_10368 :
    walk (seed 3) (evaluate true 3) 5 0x10110101 0x86301 = true := by
  decide +kernel

theorem testedD3_120 :
    walk (seed 3) (evaluate true 3) 7 0x111111001 0x21 = true := by
  decide +kernel

theorem testedD3_123 :
    walk (seed 3) (evaluate true 3) 7 0x111110002 0x321 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
