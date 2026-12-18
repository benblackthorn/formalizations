module

public import ConductorDescent.SmallNorm.SeptProgram

/-!
# Dihedral time, projected inventory 7, part 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 52.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_03468 :
    walk (seed 6) (evaluate true 6) 5 0x111010100000 0x86430 = true := by
  decide +kernel

theorem testedD6_0346957 :
    walk (seed 6) (evaluate true 6) 3 0x110100000000 0x7596430 = true := by
  decide +kernel

theorem testedD6_0346958 :
    walk (seed 6) (evaluate true 6) 3 0x110010000000 0x8596430 = true := by
  decide +kernel

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
