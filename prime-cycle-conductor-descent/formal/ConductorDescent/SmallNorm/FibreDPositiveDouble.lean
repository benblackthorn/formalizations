module

import ConductorDescent.SmallNorm.FibreDPositiveDoublePart1
public import ConductorDescent.SmallNorm.FibreDPositiveDoublePart2

/-!
# Dihedral time, projected inventory 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 7560 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD2_10 :
    walk (seed 2) (test true 2) 8 0x222101 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨passD2_100,
    passD2_102,
    passD2_103,
    trivial⟩

theorem passD2_13 :
    walk (seed 2) (test true 2) 8 0x221102 0x31 = true := by
  refine descend [0, 2, 3, 4, 5] (by decide +kernel) ?_
  exact ⟨passD2_130,
    passD2_132,
    passD2_133,
    passD2_134,
    passD2_135,
    trivial⟩

theorem passD2_1 :
    walk (seed 2) (test true 2) 9 0x222102 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨passD2_10,
    passD2_12,
    passD2_13,
    trivial⟩

theorem fullD2 : check (seed 2) true = true :=
  passD2_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
