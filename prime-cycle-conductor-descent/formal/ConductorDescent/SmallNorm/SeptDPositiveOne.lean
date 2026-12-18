module

import ConductorDescent.SmallNorm.SeptDPositiveOnePart1
import ConductorDescent.SmallNorm.SeptDPositiveOnePart2
import ConductorDescent.SmallNorm.SeptDPositiveOnePart3
public import ConductorDescent.SmallNorm.SeptDPositiveOnePart4

/-!
# Dihedral time, projected inventory 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 10080.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD1_10 :
    walk (seed 1) (evaluate true 1) 8 0x111212 0x1 = true := by
  refine descend [0, 1, 2, 3] (by decide +kernel) ?_
  exact ⟨testedD1_100,
    testedD1_101,
    testedD1_102,
    testedD1_103,
    trivial⟩

theorem testedD1_13 :
    walk (seed 1) (evaluate true 1) 8 0x110213 0x31 = true := by
  refine descend [0, 1, 2, 4, 5] (by decide +kernel) ?_
  exact ⟨testedD1_130,
    testedD1_131,
    testedD1_132,
    testedD1_134,
    testedD1_135,
    trivial⟩

theorem testedD1_1 :
    walk (seed 1) (evaluate true 1) 9 0x111213 0x1 = true := by
  refine descend [0, 1, 2, 3] (by decide +kernel) ?_
  exact ⟨testedD1_10,
    testedD1_11,
    testedD1_12,
    testedD1_13,
    trivial⟩

theorem entireD1 : checkAll true 1 = true :=
  testedD1_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
