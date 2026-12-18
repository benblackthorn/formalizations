module

import ConductorDescent.SmallNorm.FibreCPositiveDoublePart1
public import ConductorDescent.SmallNorm.FibreCPositiveDoublePart2

/-!
# Cyclic time, projected inventory 3

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 7560 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC2_10 :
    walk (seed 2) (test false 2) 8 0x222101 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨passC2_100,
    passC2_102,
    passC2_103,
    trivial⟩

theorem passC2_13 :
    walk (seed 2) (test false 2) 8 0x221102 0x31 = true := by
  refine descend [0, 2, 3, 4, 5] (by decide +kernel) ?_
  exact ⟨passC2_130,
    passC2_132,
    passC2_133,
    passC2_134,
    passC2_135,
    trivial⟩

theorem passC2_1 :
    walk (seed 2) (test false 2) 9 0x222102 0x1 = true := by
  refine descend [0, 2, 3] (by decide +kernel) ?_
  exact ⟨passC2_10,
    passC2_12,
    passC2_13,
    trivial⟩

theorem fullC2 : check (seed 2) false = true :=
  passC2_1

end ConductorDescent.SmallNorm.Time.Ten.Fibre
