module

import ConductorDescent.SmallNorm.FibreCPositiveMixedPart1
import ConductorDescent.SmallNorm.FibreCPositiveMixedPart2
public import ConductorDescent.SmallNorm.FibreCPositiveMixedPart3

/-!
# Cyclic time, projected inventory 6

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 5040 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC5_034 :
    walk (seed 5) (test false 3) 7 0x111211000 0x430 = true := by
  refine descend [3, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨passC5_0343,
    passC5_0344,
    passC5_0345,
    passC5_0346,
    trivial⟩

theorem passC5_035 :
    walk (seed 5) (test false 3) 7 0x111121000 0x530 = true := by
  refine descend [3, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨passC5_0353,
    passC5_0354,
    passC5_0355,
    passC5_0356,
    trivial⟩

theorem passC5_036 :
    walk (seed 5) (test false 3) 7 0x110221000 0x630 = true := by
  refine descend [3, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨passC5_0363,
    passC5_0364,
    passC5_0365,
    passC5_0367,
    passC5_0368,
    trivial⟩

theorem passC5_03 :
    walk (seed 5) (test false 3) 8 0x111221000 0x30 = true := by
  refine descend [3, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨passC5_033,
    passC5_034,
    passC5_035,
    passC5_036,
    trivial⟩

theorem passC5_063 :
    walk (seed 5) (test false 3) 7 0x110221000 0x360 = true := by
  refine descend [3, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨passC5_0633,
    passC5_0634,
    passC5_0635,
    passC5_0637,
    passC5_0638,
    trivial⟩

theorem passC5_06 :
    walk (seed 5) (test false 3) 8 0x110222000 0x60 = true := by
  refine descend [3, 7, 8] (by decide +kernel) ?_
  exact ⟨passC5_063,
    passC5_067,
    passC5_068,
    trivial⟩

theorem passC5_0 :
    walk (seed 5) (test false 3) 9 0x111222000 0x0 = true := by
  refine descend [3, 6] (by decide +kernel) ?_
  exact ⟨passC5_03,
    passC5_06,
    trivial⟩

theorem fullC5 : check (seed 5) false = true :=
  passC5_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre
