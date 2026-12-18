module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 4, part 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 2520.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD3_1360 :
    walk (seed 3) (evaluate true 3) 6 0x110110101 0x631 = true := by
  decide +kernel

theorem testedD3_1362 :
    walk (seed 3) (evaluate true 3) 6 0x110110002 0x2631 = true := by
  decide +kernel

theorem testedD3_1364 :
    walk (seed 3) (evaluate true 3) 6 0x110100102 0x4631 = true := by
  decide +kernel

theorem testedD3_1365 :
    walk (seed 3) (evaluate true 3) 6 0x110010102 0x5631 = true := by
  decide +kernel

theorem testedD3_1367 :
    walk (seed 3) (evaluate true 3) 6 0x100110102 0x7631 = true := by
  decide +kernel

theorem testedD3_1368 :
    walk (seed 3) (evaluate true 3) 6 0x10110102 0x8631 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
