module

import ConductorDescent.SmallNorm.SeptCPositiveDoublePart1
import ConductorDescent.SmallNorm.SeptCPositiveDoublePart2
import ConductorDescent.SmallNorm.SeptCPositiveDoublePart3
public import ConductorDescent.SmallNorm.SeptCPositiveDoublePart4

/-!
# Cyclic time, projected inventory 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 7560.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC2_103 :
    walk (seed 2) (evaluate false 2) 7 0x221101 0x301 = true := by
  refine descend [0, 2, 3, 4, 5] (by decide +kernel) ?_
  exact ⟨testedC2_1030,
    testedC2_1032,
    testedC2_1033,
    testedC2_1034,
    testedC2_1035,
    trivial⟩

theorem testedC2_10 :
    walk (seed 2) (evaluate false 2) 8 0x222101 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨testedC2_100,
    testedC2_102,
    testedC2_103,
    trivial⟩

theorem testedC2_13 :
    walk (seed 2) (evaluate false 2) 8 0x221102 0x31 = true := by
  refine descend [0, 2, 3, 4, 5] (by decide +kernel) ?_
  exact ⟨testedC2_130,
    testedC2_132,
    testedC2_133,
    testedC2_134,
    testedC2_135,
    trivial⟩

theorem testedC2_1 :
    walk (seed 2) (evaluate false 2) 9 0x222102 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨testedC2_10,
    testedC2_12,
    testedC2_13,
    trivial⟩

theorem entireC2 : checkAll false 2 = true :=
  testedC2_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
