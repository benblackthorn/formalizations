module

import ConductorDescent.SmallNorm.FibreDPositiveSplitPart1
import ConductorDescent.SmallNorm.FibreDPositiveSplitPart2
import ConductorDescent.SmallNorm.FibreDPositiveSplitPart3
import ConductorDescent.SmallNorm.FibreDPositiveSplitPart4
import ConductorDescent.SmallNorm.FibreDPositiveSplitPart5
import ConductorDescent.SmallNorm.FibreDPositiveSplitPart6
public import ConductorDescent.SmallNorm.FibreDPositiveSplitPart7

/-!
# Dihedral time, projected inventory 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 10080 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD3_1036 :
    walk (seed 3) (test true 3) 6 0x110110101 0x6301 = true := by
  refine descend [0, 2, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨passD3_10360,
    passD3_10362,
    passD3_10364,
    passD3_10365,
    passD3_10367,
    passD3_10368,
    trivial⟩

theorem passD3_103 :
    walk (seed 3) (test true 3) 7 0x111110101 0x301 = true := by
  refine descend [0, 2, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨passD3_1030,
    passD3_1032,
    passD3_1034,
    passD3_1035,
    passD3_1036,
    trivial⟩

theorem passD3_10 :
    walk (seed 3) (test true 3) 8 0x111111101 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨passD3_100,
    passD3_102,
    passD3_103,
    trivial⟩

theorem passD3_12 :
    walk (seed 3) (test true 3) 8 0x111111002 0x21 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨passD3_120,
    passD3_123,
    trivial⟩

theorem passD3_1306 :
    walk (seed 3) (test true 3) 6 0x110110101 0x6031 = true := by
  refine descend [0, 2, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨passD3_13060,
    passD3_13062,
    passD3_13064,
    passD3_13065,
    passD3_13067,
    passD3_13068,
    trivial⟩

theorem passD3_130 :
    walk (seed 3) (test true 3) 7 0x111110101 0x31 = true := by
  refine descend [0, 2, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨passD3_1300,
    passD3_1302,
    passD3_1304,
    passD3_1305,
    passD3_1306,
    trivial⟩

theorem passD3_134 :
    walk (seed 3) (test true 3) 7 0x111100102 0x431 = true := by
  refine descend [0, 2, 5, 6] (by decide +kernel) ?_
  exact ⟨passD3_1340,
    passD3_1342,
    passD3_1345,
    passD3_1346,
    trivial⟩

theorem passD3_135 :
    walk (seed 3) (test true 3) 7 0x111010102 0x531 = true := by
  refine descend [0, 2, 4, 6] (by decide +kernel) ?_
  exact ⟨passD3_1350,
    passD3_1352,
    passD3_1354,
    passD3_1356,
    trivial⟩

theorem passD3_1360 :
    walk (seed 3) (test true 3) 6 0x110110101 0x631 = true := by
  refine descend [0, 2, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨passD3_13600,
    passD3_13602,
    passD3_13604,
    passD3_13605,
    passD3_13607,
    passD3_13608,
    trivial⟩

theorem passD3_136 :
    walk (seed 3) (test true 3) 7 0x110110102 0x631 = true := by
  refine descend [0, 2, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨passD3_1360,
    passD3_1362,
    passD3_1364,
    passD3_1365,
    passD3_1367,
    passD3_1368,
    trivial⟩

theorem passD3_13 :
    walk (seed 3) (test true 3) 8 0x111110102 0x31 = true := by
  refine descend [0, 2, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨passD3_130,
    passD3_132,
    passD3_134,
    passD3_135,
    passD3_136,
    trivial⟩

theorem passD3_1 :
    walk (seed 3) (test true 3) 9 0x111111102 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨passD3_10,
    passD3_12,
    passD3_13,
    trivial⟩

theorem fullD3 : check (seed 3) true = true :=
  passD3_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
