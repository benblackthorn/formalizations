module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 6, part 1

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 1260.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD5_033 :
    walk (seed 5) (evaluate true 5) 7 0x111220000 0x330 = true := by
  decide +kernel

theorem testedD5_0343 :
    walk (seed 5) (evaluate true 5) 6 0x111210000 0x3430 = true := by
  decide +kernel

theorem testedD5_0344 :
    walk (seed 5) (evaluate true 5) 6 0x111201000 0x4430 = true := by
  decide +kernel

theorem testedD5_0345 :
    walk (seed 5) (evaluate true 5) 6 0x111111000 0x5430 = true := by
  decide +kernel

theorem testedD5_0346 :
    walk (seed 5) (evaluate true 5) 6 0x110211000 0x6430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
