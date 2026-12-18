module

import ConductorDescent.SmallNorm.SeptCPositiveOnePart1
import ConductorDescent.SmallNorm.SeptCPositiveOnePart2
import ConductorDescent.SmallNorm.SeptCPositiveOnePart3
import ConductorDescent.SmallNorm.SeptCPositiveOnePart4
public import ConductorDescent.SmallNorm.SeptCPositiveOnePart5

/-!
# Cyclic time, projected inventory 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 10080.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC1_100 :
    walk (seed 1) (evaluate false 1) 7 0x111211 0x1 = true := by
  refine descend [0, 1, 2, 3] (by decide +kernel) ?_
  exact ⟨testedC1_1000,
    testedC1_1001,
    testedC1_1002,
    testedC1_1003,
    trivial⟩

theorem testedC1_102 :
    walk (seed 1) (evaluate false 1) 7 0x111112 0x201 = true := by
  refine descend [0, 1, 2, 3] (by decide +kernel) ?_
  exact ⟨testedC1_1020,
    testedC1_1021,
    testedC1_1022,
    testedC1_1023,
    trivial⟩

theorem testedC1_103 :
    walk (seed 1) (evaluate false 1) 7 0x110212 0x301 = true := by
  refine descend [0, 1, 2, 4, 5] (by decide +kernel) ?_
  exact ⟨testedC1_1030,
    testedC1_1031,
    testedC1_1032,
    testedC1_1034,
    testedC1_1035,
    trivial⟩

theorem testedC1_10 :
    walk (seed 1) (evaluate false 1) 8 0x111212 0x1 = true := by
  refine descend [0, 1, 2, 3] (by decide +kernel) ?_
  exact ⟨testedC1_100,
    testedC1_101,
    testedC1_102,
    testedC1_103,
    trivial⟩

theorem testedC1_12 :
    walk (seed 1) (evaluate false 1) 8 0x111113 0x21 = true := by
  refine descend [0, 1, 2, 3] (by decide +kernel) ?_
  exact ⟨testedC1_120,
    testedC1_121,
    testedC1_122,
    testedC1_123,
    trivial⟩

theorem testedC1_13 :
    walk (seed 1) (evaluate false 1) 8 0x110213 0x31 = true := by
  refine descend [0, 1, 2, 4, 5] (by decide +kernel) ?_
  exact ⟨testedC1_130,
    testedC1_131,
    testedC1_132,
    testedC1_134,
    testedC1_135,
    trivial⟩

theorem testedC1_1 :
    walk (seed 1) (evaluate false 1) 9 0x111213 0x1 = true := by
  refine descend [0, 1, 2, 3] (by decide +kernel) ?_
  exact ⟨testedC1_10,
    testedC1_11,
    testedC1_12,
    testedC1_13,
    trivial⟩

theorem entireC1 : checkAll false 1 = true :=
  testedC1_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
