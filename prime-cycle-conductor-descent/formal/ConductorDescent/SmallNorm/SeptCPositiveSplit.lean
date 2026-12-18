module

import ConductorDescent.SmallNorm.SeptCPositiveSplitPart1
import ConductorDescent.SmallNorm.SeptCPositiveSplitPart2
import ConductorDescent.SmallNorm.SeptCPositiveSplitPart3
import ConductorDescent.SmallNorm.SeptCPositiveSplitPart4
import ConductorDescent.SmallNorm.SeptCPositiveSplitPart5
import ConductorDescent.SmallNorm.SeptCPositiveSplitPart6
import ConductorDescent.SmallNorm.SeptCPositiveSplitPart7
import ConductorDescent.SmallNorm.SeptCPositiveSplitPart8
public import ConductorDescent.SmallNorm.SeptCPositiveSplitPart9
import ConductorDescent.SmallNorm.SeptCPositiveSplitPart10
import ConductorDescent.SmallNorm.SeptCPositiveSplitPart11

/-!
# Cyclic time, projected inventory 4

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 10080.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC3_1003 :
    walk (seed 3) (evaluate false 3) 6 0x111110100 0x3001 = true := by
  refine descend [2, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC3_10032,
    testedC3_10034,
    testedC3_10035,
    testedC3_10036,
    trivial⟩

theorem testedC3_100 :
    walk (seed 3) (evaluate false 3) 7 0x111111100 0x1 = true := by
  refine descend [2, 3] (by decide +kernel) ?_
  exact ⟨testedC3_1002,
    testedC3_1003,
    trivial⟩

theorem testedC3_1023 :
    walk (seed 3) (evaluate false 3) 6 0x111110001 0x3201 = true := by
  refine descend [0, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC3_10230,
    testedC3_10234,
    testedC3_10235,
    testedC3_10236,
    trivial⟩

theorem testedC3_102 :
    walk (seed 3) (evaluate false 3) 7 0x111111001 0x201 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨testedC3_1020,
    testedC3_1023,
    trivial⟩

theorem testedC3_1032 :
    walk (seed 3) (evaluate false 3) 6 0x111110001 0x2301 = true := by
  refine descend [0, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC3_10320,
    testedC3_10324,
    testedC3_10325,
    testedC3_10326,
    trivial⟩

theorem testedC3_1034 :
    walk (seed 3) (evaluate false 3) 6 0x111100101 0x4301 = true := by
  refine descend [0, 2, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC3_10340,
    testedC3_10342,
    testedC3_10345,
    testedC3_10346,
    trivial⟩

theorem testedC3_1035 :
    walk (seed 3) (evaluate false 3) 6 0x111010101 0x5301 = true := by
  refine descend [0, 2, 4, 6] (by decide +kernel) ?_
  exact ⟨testedC3_10350,
    testedC3_10352,
    testedC3_10354,
    testedC3_10356,
    trivial⟩

theorem testedC3_1036 :
    walk (seed 3) (evaluate false 3) 6 0x110110101 0x6301 = true := by
  refine descend [0, 2, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨testedC3_10360,
    testedC3_10362,
    testedC3_10364,
    testedC3_10365,
    testedC3_10367,
    testedC3_10368,
    trivial⟩

theorem testedC3_103 :
    walk (seed 3) (evaluate false 3) 7 0x111110101 0x301 = true := by
  refine descend [0, 2, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC3_1030,
    testedC3_1032,
    testedC3_1034,
    testedC3_1035,
    testedC3_1036,
    trivial⟩

theorem testedC3_10 :
    walk (seed 3) (evaluate false 3) 8 0x111111101 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨testedC3_100,
    testedC3_102,
    testedC3_103,
    trivial⟩

theorem testedC3_1236 :
    walk (seed 3) (evaluate false 3) 6 0x110110002 0x6321 = true := by
  refine descend [0, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨testedC3_12360,
    testedC3_12364,
    testedC3_12365,
    testedC3_12367,
    testedC3_12368,
    trivial⟩

theorem testedC3_123 :
    walk (seed 3) (evaluate false 3) 7 0x111110002 0x321 = true := by
  refine descend [0, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC3_1230,
    testedC3_1234,
    testedC3_1235,
    testedC3_1236,
    trivial⟩

theorem testedC3_12 :
    walk (seed 3) (evaluate false 3) 8 0x111111002 0x21 = true := by
  refine descend [0, 3] (by decide +kernel) ?_
  exact ⟨testedC3_120,
    testedC3_123,
    trivial⟩

theorem testedC3_134 :
    walk (seed 3) (evaluate false 3) 7 0x111100102 0x431 = true := by
  refine descend [0, 2, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC3_1340,
    testedC3_1342,
    testedC3_1345,
    testedC3_1346,
    trivial⟩

theorem testedC3_136 :
    walk (seed 3) (evaluate false 3) 7 0x110110102 0x631 = true := by
  refine descend [0, 2, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨testedC3_1360,
    testedC3_1362,
    testedC3_1364,
    testedC3_1365,
    testedC3_1367,
    testedC3_1368,
    trivial⟩

theorem testedC3_13 :
    walk (seed 3) (evaluate false 3) 8 0x111110102 0x31 = true := by
  refine descend [0, 2, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC3_130,
    testedC3_132,
    testedC3_134,
    testedC3_135,
    testedC3_136,
    trivial⟩

theorem testedC3_1 :
    walk (seed 3) (evaluate false 3) 9 0x111111102 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨testedC3_10,
    testedC3_12,
    testedC3_13,
    trivial⟩

theorem entireC3 : checkAll false 3 = true :=
  testedC3_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
