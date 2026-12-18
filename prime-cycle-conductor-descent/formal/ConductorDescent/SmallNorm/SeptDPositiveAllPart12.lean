module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 7, part 12

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 119.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_0367459ba :
    walk (seed 6) (evaluate true 6) 1 0x100000000 0xab9547630 = true := by
  decide +kernel

theorem testedD6_036748 :
    walk (seed 6) (evaluate true 6) 4 0x111000100000 0x847630 = true := by
  decide +kernel

theorem testedD6_036749 :
    walk (seed 6) (evaluate true 6) 4 0x110100100000 0x947630 = true := by
  decide +kernel

theorem testedD6_03675 :
    walk (seed 6) (evaluate true 6) 5 0x111100010000 0x57630 = true := by
  decide +kernel

theorem testedD6_03678 :
    walk (seed 6) (evaluate true 6) 5 0x111000110000 0x87630 = true := by
  decide +kernel

theorem testedD6_0367945 :
    walk (seed 6) (evaluate true 6) 3 0x110100000000 0x5497630 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
