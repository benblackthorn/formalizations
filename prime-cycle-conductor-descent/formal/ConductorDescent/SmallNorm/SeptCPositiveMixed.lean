module

import ConductorDescent.SmallNorm.SeptCPositiveMixedPart1
import ConductorDescent.SmallNorm.SeptCPositiveMixedPart2
import ConductorDescent.SmallNorm.SeptCPositiveMixedPart3
import ConductorDescent.SmallNorm.SeptCPositiveMixedPart4
public import ConductorDescent.SmallNorm.SeptCPositiveMixedPart5

/-!
# Cyclic time, projected inventory 6

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 5040.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC5_0336 :
    walk (seed 5) (evaluate false 5) 6 0x110220000 0x6330 = true := by
  refine descend [4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨testedC5_03364,
    testedC5_03365,
    testedC5_03367,
    testedC5_03368,
    trivial⟩

theorem testedC5_033 :
    walk (seed 5) (evaluate false 5) 7 0x111220000 0x330 = true := by
  refine descend [4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC5_0334,
    testedC5_0335,
    testedC5_0336,
    trivial⟩

theorem testedC5_0346 :
    walk (seed 5) (evaluate false 5) 6 0x110211000 0x6430 = true := by
  refine descend [3, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨testedC5_03463,
    testedC5_03464,
    testedC5_03465,
    testedC5_03467,
    testedC5_03468,
    trivial⟩

theorem testedC5_034 :
    walk (seed 5) (evaluate false 5) 7 0x111211000 0x430 = true := by
  refine descend [3, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC5_0343,
    testedC5_0344,
    testedC5_0345,
    testedC5_0346,
    trivial⟩

theorem testedC5_035 :
    walk (seed 5) (evaluate false 5) 7 0x111121000 0x530 = true := by
  refine descend [3, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC5_0353,
    testedC5_0354,
    testedC5_0355,
    testedC5_0356,
    trivial⟩

theorem testedC5_0367 :
    walk (seed 5) (evaluate false 5) 6 0x100221000 0x7630 = true := by
  refine descend [3, 4, 5, 8] (by decide +kernel) ?_
  exact ⟨testedC5_03673,
    testedC5_03674,
    testedC5_03675,
    testedC5_03678,
    trivial⟩

theorem testedC5_036 :
    walk (seed 5) (evaluate false 5) 7 0x110221000 0x630 = true := by
  refine descend [3, 4, 5, 7, 8] (by decide +kernel) ?_
  exact ⟨testedC5_0363,
    testedC5_0364,
    testedC5_0365,
    testedC5_0367,
    testedC5_0368,
    trivial⟩

theorem testedC5_03 :
    walk (seed 5) (evaluate false 5) 8 0x111221000 0x30 = true := by
  refine descend [3, 4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC5_033,
    testedC5_034,
    testedC5_035,
    testedC5_036,
    trivial⟩

theorem testedC5_0 :
    walk (seed 5) (evaluate false 5) 9 0x111222000 0x0 = true := by
  refine descend [3, 6] (by decide +kernel) ?_
  exact ⟨testedC5_03,
    testedC5_06,
    trivial⟩

theorem entireC5 : checkAll false 5 = true :=
  testedC5_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
