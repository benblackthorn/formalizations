module

import ConductorDescent.SmallNorm.FibreCPositiveOnePart1
import ConductorDescent.SmallNorm.FibreCPositiveOnePart2
public import ConductorDescent.SmallNorm.FibreCPositiveOnePart3

/-!
# Cyclic time, projected inventory 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 10080 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC1_10 :
    walk (seed 1) (test false 2) 8 0x111212 0x1 = true := by
  refine descend [0, 1, 2, 3] (by decide +kernel) ?_
  exact ⟨passC1_100,
    passC1_101,
    passC1_102,
    passC1_103,
    trivial⟩

theorem passC1_12 :
    walk (seed 1) (test false 2) 8 0x111113 0x21 = true := by
  refine descend [0, 1, 2, 3] (by decide +kernel) ?_
  exact ⟨passC1_120,
    passC1_121,
    passC1_122,
    passC1_123,
    trivial⟩

theorem passC1_13 :
    walk (seed 1) (test false 2) 8 0x110213 0x31 = true := by
  refine descend [0, 1, 2, 4, 5] (by decide +kernel) ?_
  exact ⟨passC1_130,
    passC1_131,
    passC1_132,
    passC1_134,
    passC1_135,
    trivial⟩

theorem passC1_1 :
    walk (seed 1) (test false 2) 9 0x111213 0x1 = true := by
  refine descend [0, 1, 2, 3] (by decide +kernel) ?_
  exact ⟨passC1_10,
    passC1_11,
    passC1_12,
    passC1_13,
    trivial⟩

theorem fullC1 : check (seed 1) false = true :=
  passC1_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
