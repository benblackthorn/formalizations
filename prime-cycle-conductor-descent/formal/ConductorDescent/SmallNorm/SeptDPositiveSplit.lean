module

import ConductorDescent.SmallNorm.SeptDPositiveSplitPart1
import ConductorDescent.SmallNorm.SeptDPositiveSplitPart2
import ConductorDescent.SmallNorm.SeptDPositiveSplitPart3
public import ConductorDescent.SmallNorm.SeptDPositiveSplitPart4

/-!
# Dihedral time, projected inventory 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 10080.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD3_1036 :
    walk (seed 3) (evaluate true 3) 6 0x110110101 0x6301 = true := by
  refine descend [0, 2, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨testedD3_10360,
    testedD3_10362,
    testedD3_10364,
    testedD3_10365,
    testedD3_10367,
    testedD3_10368,
    trivial⟩

theorem testedD3_103 :
    walk (seed 3) (evaluate true 3) 7 0x111110101 0x301 = true := by
  refine descend [0, 2, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedD3_1030,
    testedD3_1032,
    testedD3_1034,
    testedD3_1035,
    testedD3_1036,
    trivial⟩

theorem testedD3_10 :
    walk (seed 3) (evaluate true 3) 8 0x111111101 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨testedD3_100,
    testedD3_102,
    testedD3_103,
    trivial⟩

theorem testedD3_12 :
    walk (seed 3) (evaluate true 3) 8 0x111111002 0x21 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨testedD3_120,
    testedD3_123,
    trivial⟩

theorem testedD3_136 :
    walk (seed 3) (evaluate true 3) 7 0x110110102 0x631 = true := by
  refine descend [0, 2, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨testedD3_1360,
    testedD3_1362,
    testedD3_1364,
    testedD3_1365,
    testedD3_1367,
    testedD3_1368,
    trivial⟩

theorem testedD3_13 :
    walk (seed 3) (evaluate true 3) 8 0x111110102 0x31 = true := by
  refine descend [0, 2, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedD3_130,
    testedD3_132,
    testedD3_134,
    testedD3_135,
    testedD3_136,
    trivial⟩

theorem testedD3_1 :
    walk (seed 3) (evaluate true 3) 9 0x111111102 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨testedD3_10,
    testedD3_12,
    testedD3_13,
    trivial⟩

theorem entireD3 : checkAll true 3 = true :=
  testedD3_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
