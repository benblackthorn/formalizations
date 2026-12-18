module

import ConductorDescent.SmallNorm.SeptDPositiveDoublePart1
public import ConductorDescent.SmallNorm.SeptDPositiveDoublePart2

/-!
# Dihedral time, projected inventory 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 7560.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD2_10 :
    walk (seed 2) (evaluate true 2) 8 0x222101 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨testedD2_100,
    testedD2_102,
    testedD2_103,
    trivial⟩

theorem testedD2_13 :
    walk (seed 2) (evaluate true 2) 8 0x221102 0x31 = true := by
  refine descend [0, 2, 3, 4, 5] (by decide +kernel) ?_
  exact ⟨testedD2_130,
    testedD2_132,
    testedD2_133,
    testedD2_134,
    testedD2_135,
    trivial⟩

theorem testedD2_1 :
    walk (seed 2) (evaluate true 2) 9 0x222102 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨testedD2_10,
    testedD2_12,
    testedD2_13,
    trivial⟩

theorem entireD2 : checkAll true 2 = true :=
  testedD2_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
