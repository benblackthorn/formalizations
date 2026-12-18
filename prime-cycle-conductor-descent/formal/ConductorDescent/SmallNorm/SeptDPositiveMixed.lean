module

import ConductorDescent.SmallNorm.SeptDPositiveMixedPart1
import ConductorDescent.SmallNorm.SeptDPositiveMixedPart2
public import ConductorDescent.SmallNorm.SeptDPositiveMixedPart3

/-!
# Dihedral time, projected inventory 6

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 5040.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD5_034 :
    walk (seed 5) (evaluate true 5) 7 0x111211000 0x430 = true := by
  refine descend [3, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedD5_0343,
    testedD5_0344,
    testedD5_0345,
    testedD5_0346,
    trivial⟩

theorem testedD5_03 :
    walk (seed 5) (evaluate true 5) 8 0x111221000 0x30 = true := by
  refine descend [3, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedD5_033,
    testedD5_034,
    testedD5_035,
    testedD5_036,
    trivial⟩

theorem testedD5_0 :
    walk (seed 5) (evaluate true 5) 9 0x111222000 0x0 = true := by
  refine descend [3, 6] (by decide +kernel) ?_
  exact ⟨testedD5_03,
    testedD5_06,
    trivial⟩

theorem entireD5 : checkAll true 5 = true :=
  testedD5_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
