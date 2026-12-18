module

import ConductorDescent.SmallNorm.FibreDPositiveOnePart1
import ConductorDescent.SmallNorm.FibreDPositiveOnePart2
public import ConductorDescent.SmallNorm.FibreDPositiveOnePart3

/-!
# Dihedral time, projected inventory 2

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 10080 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD1_10 :
    walk (seed 1) (test true 2) 8 0x111212 0x1 = true := by
  refine descend [0, 1, 2, 3] (by decide +kernel) ?_
  exact ⟨passD1_100,
    passD1_101,
    passD1_102,
    passD1_103,
    trivial⟩

theorem passD1_12 :
    walk (seed 1) (test true 2) 8 0x111113 0x21 = true := by
  refine descend [0, 1, 2, 3] (by decide +kernel) ?_
  exact ⟨passD1_120,
    passD1_121,
    passD1_122,
    passD1_123,
    trivial⟩

theorem passD1_13 :
    walk (seed 1) (test true 2) 8 0x110213 0x31 = true := by
  refine descend [0, 1, 2, 4, 5] (by decide +kernel) ?_
  exact ⟨passD1_130,
    passD1_131,
    passD1_132,
    passD1_134,
    passD1_135,
    trivial⟩

theorem passD1_1 :
    walk (seed 1) (test true 2) 9 0x111213 0x1 = true := by
  refine descend [0, 1, 2, 3] (by decide +kernel) ?_
  exact ⟨passD1_10,
    passD1_11,
    passD1_12,
    passD1_13,
    trivial⟩

theorem fullD1 : check (seed 1) true = true :=
  passD1_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
