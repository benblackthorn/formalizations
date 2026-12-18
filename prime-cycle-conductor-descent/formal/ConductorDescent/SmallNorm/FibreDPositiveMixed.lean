module

import ConductorDescent.SmallNorm.FibreDPositiveMixedPart1
public import ConductorDescent.SmallNorm.FibreDPositiveMixedPart2

/-!
# Dihedral time, projected inventory 6

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 5040 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD5_036 :
    walk (seed 5) (test true 3) 7 0x110221000 0x630 = true := by
  refine descend [3, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨passD5_0363,
    passD5_0364,
    passD5_0365,
    passD5_0367,
    passD5_0368,
    trivial⟩

theorem passD5_03 :
    walk (seed 5) (test true 3) 8 0x111221000 0x30 = true := by
  refine descend [3, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨passD5_033,
    passD5_034,
    passD5_035,
    passD5_036,
    trivial⟩

theorem passD5_063 :
    walk (seed 5) (test true 3) 7 0x110221000 0x360 = true := by
  refine descend [3, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨passD5_0633,
    passD5_0634,
    passD5_0635,
    passD5_0637,
    passD5_0638,
    trivial⟩

theorem passD5_06 :
    walk (seed 5) (test true 3) 8 0x110222000 0x60 = true := by
  refine descend [3, 7, 8] (by decide +kernel) ?_
  exact ⟨passD5_063,
    passD5_067,
    passD5_068,
    trivial⟩

theorem passD5_0 :
    walk (seed 5) (test true 3) 9 0x111222000 0x0 = true := by
  refine descend [3, 6] (by decide +kernel) ?_
  exact ⟨passD5_03,
    passD5_06,
    trivial⟩

theorem fullD5 : check (seed 5) true = true :=
  passD5_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre
