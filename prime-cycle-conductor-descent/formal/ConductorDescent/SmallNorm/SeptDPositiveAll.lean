module

import ConductorDescent.SmallNorm.SeptDPositiveAllPart1
import ConductorDescent.SmallNorm.SeptDPositiveAllPart2
import ConductorDescent.SmallNorm.SeptDPositiveAllPart3
import ConductorDescent.SmallNorm.SeptDPositiveAllPart4
import ConductorDescent.SmallNorm.SeptDPositiveAllPart5
import ConductorDescent.SmallNorm.SeptDPositiveAllPart6
import ConductorDescent.SmallNorm.SeptDPositiveAllPart7
import ConductorDescent.SmallNorm.SeptDPositiveAllPart8
public import ConductorDescent.SmallNorm.SeptDPositiveAllPart9
import ConductorDescent.SmallNorm.SeptDPositiveAllPart10
import ConductorDescent.SmallNorm.SeptDPositiveAllPart11
import ConductorDescent.SmallNorm.SeptDPositiveAllPart12
import ConductorDescent.SmallNorm.SeptDPositiveAllPart13
import ConductorDescent.SmallNorm.SeptDPositiveAllPart14
import ConductorDescent.SmallNorm.SeptDPositiveAllPart15
import ConductorDescent.SmallNorm.SeptDPositiveAllPart16
import ConductorDescent.SmallNorm.SeptDPositiveAllPart17
import ConductorDescent.SmallNorm.SeptDPositiveAllPart18

/-!
# Dihedral time, projected inventory 7

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 2240.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedD6_03467 :
    walk (seed 6) (evaluate true 6) 5 0x111100100000 0x76430 = true := by
  refine descend [5, 8, 9] (by decide +kernel) ?_
  exact ⟨testedD6_034675,
    testedD6_034678,
    testedD6_034679,
    trivial⟩

theorem testedD6_034695 :
    walk (seed 6) (evaluate true 6) 4 0x110110000000 0x596430 = true := by
  refine descend [7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedD6_0346957,
    testedD6_0346958,
    testedD6_034695a,
    testedD6_034695b,
    trivial⟩

theorem testedD6_03469 :
    walk (seed 6) (evaluate true 6) 5 0x110110100000 0x96430 = true := by
  refine descend [5, 7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedD6_034695,
    testedD6_034697,
    testedD6_034698,
    testedD6_03469a,
    testedD6_03469b,
    trivial⟩

theorem testedD6_0346 :
    walk (seed 6) (evaluate true 6) 6 0x111110100000 0x6430 = true := by
  refine descend [5, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨testedD6_03465,
    testedD6_03467,
    testedD6_03468,
    testedD6_03469,
    trivial⟩

theorem testedD6_034 :
    walk (seed 6) (evaluate true 6) 7 0x111111100000 0x430 = true := by
  refine descend [5, 6] (by decide +kernel) ?_
  exact ⟨testedD6_0345,
    testedD6_0346,
    trivial⟩

theorem testedD6_035694 :
    walk (seed 6) (evaluate true 6) 4 0x110110000000 0x496530 = true := by
  refine descend [7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedD6_0356947,
    testedD6_0356948,
    testedD6_035694a,
    testedD6_035694b,
    trivial⟩

theorem testedD6_03569 :
    walk (seed 6) (evaluate true 6) 5 0x110110010000 0x96530 = true := by
  refine descend [4, 7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedD6_035694,
    testedD6_035697,
    testedD6_035698,
    testedD6_03569a,
    testedD6_03569b,
    trivial⟩

theorem testedD6_0356 :
    walk (seed 6) (evaluate true 6) 6 0x111110010000 0x6530 = true := by
  refine descend [4, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨testedD6_03564,
    testedD6_03567,
    testedD6_03568,
    testedD6_03569,
    trivial⟩

theorem testedD6_035 :
    walk (seed 6) (evaluate true 6) 7 0x111111010000 0x530 = true := by
  refine descend [4, 6] (by decide +kernel) ?_
  exact ⟨testedD6_0354,
    testedD6_0356,
    trivial⟩

theorem testedD6_0364 :
    walk (seed 6) (evaluate true 6) 6 0x111110100000 0x4630 = true := by
  refine descend [5, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨testedD6_03645,
    testedD6_03647,
    testedD6_03648,
    testedD6_03649,
    trivial⟩

theorem testedD6_0365 :
    walk (seed 6) (evaluate true 6) 6 0x111110010000 0x5630 = true := by
  refine descend [4, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨testedD6_03654,
    testedD6_03657,
    testedD6_03658,
    testedD6_03659,
    trivial⟩

theorem testedD6_03674598b :
    walk (seed 6) (evaluate true 6) 1 0x10000000000 0xb89547630 = true := by
  refine descend [10] (by decide +kernel) ?_
  exact ⟨testedD6_03674598ba,
    trivial⟩

theorem testedD6_03674598 :
    walk (seed 6) (evaluate true 6) 2 0x110000000000 0x89547630 = true := by
  refine descend [10, 11] (by decide +kernel) ?_
  exact ⟨testedD6_03674598a,
    testedD6_03674598b,
    trivial⟩

theorem testedD6_0367459b8 :
    walk (seed 6) (evaluate true 6) 1 0x10000000000 0x8b9547630 = true := by
  refine descend [10] (by decide +kernel) ?_
  exact ⟨testedD6_0367459b8a,
    trivial⟩

theorem testedD6_0367459b :
    walk (seed 6) (evaluate true 6) 2 0x10100000000 0xb9547630 = true := by
  refine descend [8, 10] (by decide +kernel) ?_
  exact ⟨testedD6_0367459b8,
    testedD6_0367459ba,
    trivial⟩

theorem testedD6_0367459 :
    walk (seed 6) (evaluate true 6) 3 0x110100000000 0x9547630 = true := by
  refine descend [8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedD6_03674598,
    testedD6_0367459a,
    testedD6_0367459b,
    trivial⟩

theorem testedD6_036745 :
    walk (seed 6) (evaluate true 6) 4 0x111100000000 0x547630 = true := by
  refine descend [8, 9] (by decide +kernel) ?_
  exact ⟨testedD6_0367458,
    testedD6_0367459,
    trivial⟩

theorem testedD6_03674 :
    walk (seed 6) (evaluate true 6) 5 0x111100100000 0x47630 = true := by
  refine descend [5, 8, 9] (by decide +kernel) ?_
  exact ⟨testedD6_036745,
    testedD6_036748,
    testedD6_036749,
    trivial⟩

theorem testedD6_0367948ba :
    walk (seed 6) (evaluate true 6) 1 0x100000 0xab8497630 = true := by
  refine descend [5] (by decide +kernel) ?_
  exact ⟨testedD6_0367948ba5,
    trivial⟩

theorem testedD6_0367948b :
    walk (seed 6) (evaluate true 6) 2 0x10000100000 0xb8497630 = true := by
  refine descend [5, 10] (by decide +kernel) ?_
  exact ⟨testedD6_0367948b5,
    testedD6_0367948ba,
    trivial⟩

theorem testedD6_0367948 :
    walk (seed 6) (evaluate true 6) 3 0x110000100000 0x8497630 = true := by
  refine descend [5, 10, 11] (by decide +kernel) ?_
  exact ⟨testedD6_03679485,
    testedD6_0367948a,
    testedD6_0367948b,
    trivial⟩

theorem testedD6_036794 :
    walk (seed 6) (evaluate true 6) 4 0x110100100000 0x497630 = true := by
  refine descend [5, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedD6_0367945,
    testedD6_0367948,
    testedD6_036794a,
    testedD6_036794b,
    trivial⟩

theorem testedD6_03679 :
    walk (seed 6) (evaluate true 6) 5 0x110100110000 0x97630 = true := by
  refine descend [4, 5, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedD6_036794,
    testedD6_036795,
    testedD6_036798,
    testedD6_03679a,
    testedD6_03679b,
    trivial⟩

theorem testedD6_0367 :
    walk (seed 6) (evaluate true 6) 6 0x111100110000 0x7630 = true := by
  refine descend [4, 5, 8, 9] (by decide +kernel) ?_
  exact ⟨testedD6_03674,
    testedD6_03675,
    testedD6_03678,
    testedD6_03679,
    trivial⟩

theorem testedD6_03689 :
    walk (seed 6) (evaluate true 6) 5 0x110010110000 0x98630 = true := by
  refine descend [4, 5, 7, 10, 11] (by decide +kernel) ?_
  exact ⟨testedD6_036894,
    testedD6_036895,
    testedD6_036897,
    testedD6_03689a,
    testedD6_03689b,
    trivial⟩

theorem testedD6_0368 :
    walk (seed 6) (evaluate true 6) 6 0x111010110000 0x8630 = true := by
  refine descend [4, 5, 7, 9] (by decide +kernel) ?_
  exact ⟨testedD6_03684,
    testedD6_03685,
    testedD6_03687,
    testedD6_03689,
    trivial⟩

theorem testedD6_03694 :
    walk (seed 6) (evaluate true 6) 5 0x110110100000 0x49630 = true := by
  refine descend [5, 7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedD6_036945,
    testedD6_036947,
    testedD6_036948,
    testedD6_03694a,
    testedD6_03694b,
    trivial⟩

theorem testedD6_03695 :
    walk (seed 6) (evaluate true 6) 5 0x110110010000 0x59630 = true := by
  refine descend [4, 7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedD6_036954,
    testedD6_036957,
    testedD6_036958,
    testedD6_03695a,
    testedD6_03695b,
    trivial⟩

theorem testedD6_0369 :
    walk (seed 6) (evaluate true 6) 6 0x110110110000 0x9630 = true := by
  refine descend [4, 5, 7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedD6_03694,
    testedD6_03695,
    testedD6_03697,
    testedD6_03698,
    testedD6_0369a,
    testedD6_0369b,
    trivial⟩

theorem testedD6_036 :
    walk (seed 6) (evaluate true 6) 7 0x111110110000 0x630 = true := by
  refine descend [4, 5, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨testedD6_0364,
    testedD6_0365,
    testedD6_0367,
    testedD6_0368,
    testedD6_0369,
    trivial⟩

theorem testedD6_03 :
    walk (seed 6) (evaluate true 6) 8 0x111111110000 0x30 = true := by
  refine descend [4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedD6_034,
    testedD6_035,
    testedD6_036,
    trivial⟩

theorem testedD6_0 :
    walk (seed 6) (evaluate true 6) 9 0x111111111000 0x0 = true := by
  refine descend [3] (by decide +kernel) ?_
  exact ⟨testedD6_03,
    trivial⟩

theorem entireD6 : checkAll true 6 = true :=
  testedD6_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
