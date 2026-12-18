module

import ConductorDescent.SmallNorm.FibreCPositiveSplitPart1
import ConductorDescent.SmallNorm.FibreCPositiveSplitPart2
import ConductorDescent.SmallNorm.FibreCPositiveSplitPart3
import ConductorDescent.SmallNorm.FibreCPositiveSplitPart4
public import ConductorDescent.SmallNorm.FibreCPositiveSplitPart5

/-!
# Cyclic time, projected inventory 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 10080 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC3_103 :
    walk (seed 3) (test false 3) 7 0x111110101 0x301 = true := by
  refine descend [0, 2, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨passC3_1030,
    passC3_1032,
    passC3_1034,
    passC3_1035,
    passC3_1036,
    trivial⟩

theorem passC3_10 :
    walk (seed 3) (test false 3) 8 0x111111101 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨passC3_100,
    passC3_102,
    passC3_103,
    trivial⟩

theorem passC3_12 :
    walk (seed 3) (test false 3) 8 0x111111002 0x21 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨passC3_120,
    passC3_123,
    trivial⟩

theorem passC3_130 :
    walk (seed 3) (test false 3) 7 0x111110101 0x31 = true := by
  refine descend [0, 2, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨passC3_1300,
    passC3_1302,
    passC3_1304,
    passC3_1305,
    passC3_1306,
    trivial⟩

theorem passC3_135 :
    walk (seed 3) (test false 3) 7 0x111010102 0x531 = true := by
  refine descend [0, 2, 4, 6] (by decide +kernel) ?_
  exact ⟨passC3_1350,
    passC3_1352,
    passC3_1354,
    passC3_1356,
    trivial⟩

theorem passC3_136 :
    walk (seed 3) (test false 3) 7 0x110110102 0x631 = true := by
  refine descend [0, 2, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨passC3_1360,
    passC3_1362,
    passC3_1364,
    passC3_1365,
    passC3_1367,
    passC3_1368,
    trivial⟩

theorem passC3_13 :
    walk (seed 3) (test false 3) 8 0x111110102 0x31 = true := by
  refine descend [0, 2, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨passC3_130,
    passC3_132,
    passC3_134,
    passC3_135,
    passC3_136,
    trivial⟩

theorem passC3_1 :
    walk (seed 3) (test false 3) 9 0x111111102 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨passC3_10,
    passC3_12,
    passC3_13,
    trivial⟩

theorem fullC3 : check (seed 3) false = true :=
  passC3_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
