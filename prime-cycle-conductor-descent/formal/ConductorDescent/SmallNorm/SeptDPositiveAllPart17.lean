module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 7, part 17

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 240.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_03697 :
    walk (seed 6) (evaluate true 6) 5 0x110100110000 0x79630 = true := by
  decide +kernel

theorem testedD6_03698 :
    walk (seed 6) (evaluate true 6) 5 0x110010110000 0x89630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
