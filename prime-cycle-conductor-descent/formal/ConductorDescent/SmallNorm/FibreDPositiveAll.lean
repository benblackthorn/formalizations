module

import ConductorDescent.SmallNorm.FibreDPositiveAllPart1
import ConductorDescent.SmallNorm.FibreDPositiveAllPart2
import ConductorDescent.SmallNorm.FibreDPositiveAllPart3
import ConductorDescent.SmallNorm.FibreDPositiveAllPart4
import ConductorDescent.SmallNorm.FibreDPositiveAllPart5
import ConductorDescent.SmallNorm.FibreDPositiveAllPart6
import ConductorDescent.SmallNorm.FibreDPositiveAllPart7
public import ConductorDescent.SmallNorm.FibreDPositiveAllPart8

/-!
# Dihedral time, projected inventory 7

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 2240 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passD6_03467 :
    walk (seed 6) (test true 4) 5 0x111100100000 0x76430 = true := by
  refine descend [5, 8, 9] (by decide +kernel) ?_
  exact ⟨passD6_034675,
    passD6_034678,
    passD6_034679,
    trivial⟩

theorem passD6_0346 :
    walk (seed 6) (test true 4) 6 0x111110100000 0x6430 = true := by
  refine descend [5, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨passD6_03465,
    passD6_03467,
    passD6_03468,
    passD6_03469,
    trivial⟩

theorem passD6_034 :
    walk (seed 6) (test true 4) 7 0x111111100000 0x430 = true := by
  refine descend [5, 6] (by decide +kernel) ?_
  exact ⟨passD6_0345,
    passD6_0346,
    trivial⟩

theorem passD6_03568 :
    walk (seed 6) (test true 4) 5 0x111010010000 0x86530 = true := by
  refine descend [4, 7, 9] (by decide +kernel) ?_
  exact ⟨passD6_035684,
    passD6_035687,
    passD6_035689,
    trivial⟩

theorem passD6_0356 :
    walk (seed 6) (test true 4) 6 0x111110010000 0x6530 = true := by
  refine descend [4, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨passD6_03564,
    passD6_03567,
    passD6_03568,
    passD6_03569,
    trivial⟩

theorem passD6_035 :
    walk (seed 6) (test true 4) 7 0x111111010000 0x530 = true := by
  refine descend [4, 6] (by decide +kernel) ?_
  exact ⟨passD6_0354,
    passD6_0356,
    trivial⟩

theorem passD6_03647 :
    walk (seed 6) (test true 4) 5 0x111100100000 0x74630 = true := by
  refine descend [5, 8, 9] (by decide +kernel) ?_
  exact ⟨passD6_036475,
    passD6_036478,
    passD6_036479,
    trivial⟩

theorem passD6_0364 :
    walk (seed 6) (test true 4) 6 0x111110100000 0x4630 = true := by
  refine descend [5, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨passD6_03645,
    passD6_03647,
    passD6_03648,
    passD6_03649,
    trivial⟩

theorem passD6_03658 :
    walk (seed 6) (test true 4) 5 0x111010010000 0x85630 = true := by
  refine descend [4, 7, 9] (by decide +kernel) ?_
  exact ⟨passD6_036584,
    passD6_036587,
    passD6_036589,
    trivial⟩

theorem passD6_0365 :
    walk (seed 6) (test true 4) 6 0x111110010000 0x5630 = true := by
  refine descend [4, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨passD6_03654,
    passD6_03657,
    passD6_03658,
    passD6_03659,
    trivial⟩

theorem passD6_036749 :
    walk (seed 6) (test true 4) 4 0x110100100000 0x947630 = true := by
  refine descend [5, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨passD6_0367495,
    passD6_0367498,
    passD6_036749a,
    passD6_036749b,
    trivial⟩

theorem passD6_03674 :
    walk (seed 6) (test true 4) 5 0x111100100000 0x47630 = true := by
  refine descend [5, 8, 9] (by decide +kernel) ?_
  exact ⟨passD6_036745,
    passD6_036748,
    passD6_036749,
    trivial⟩

theorem passD6_036759 :
    walk (seed 6) (test true 4) 4 0x110100010000 0x957630 = true := by
  refine descend [4, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨passD6_0367594,
    passD6_0367598,
    passD6_036759a,
    passD6_036759b,
    trivial⟩

theorem passD6_03675 :
    walk (seed 6) (test true 4) 5 0x111100010000 0x57630 = true := by
  refine descend [4, 8, 9] (by decide +kernel) ?_
  exact ⟨passD6_036754,
    passD6_036758,
    passD6_036759,
    trivial⟩

theorem passD6_03679 :
    walk (seed 6) (test true 4) 5 0x110100110000 0x97630 = true := by
  refine descend [4, 5, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨passD6_036794,
    passD6_036795,
    passD6_036798,
    passD6_03679a,
    passD6_03679b,
    trivial⟩

theorem passD6_0367 :
    walk (seed 6) (test true 4) 6 0x111100110000 0x7630 = true := by
  refine descend [4, 5, 8, 9] (by decide +kernel) ?_
  exact ⟨passD6_03674,
    passD6_03675,
    passD6_03678,
    passD6_03679,
    trivial⟩

theorem passD6_036849 :
    walk (seed 6) (test true 4) 4 0x110010100000 0x948630 = true := by
  refine descend [5, 7, 10, 11] (by decide +kernel) ?_
  exact ⟨passD6_0368495,
    passD6_0368497,
    passD6_036849a,
    passD6_036849b,
    trivial⟩

theorem passD6_03684 :
    walk (seed 6) (test true 4) 5 0x111010100000 0x48630 = true := by
  refine descend [5, 7, 9] (by decide +kernel) ?_
  exact ⟨passD6_036845,
    passD6_036847,
    passD6_036849,
    trivial⟩

theorem passD6_036859 :
    walk (seed 6) (test true 4) 4 0x110010010000 0x958630 = true := by
  refine descend [4, 7, 10, 11] (by decide +kernel) ?_
  exact ⟨passD6_0368594,
    passD6_0368597,
    passD6_036859a,
    passD6_036859b,
    trivial⟩

theorem passD6_03685 :
    walk (seed 6) (test true 4) 5 0x111010010000 0x58630 = true := by
  refine descend [4, 7, 9] (by decide +kernel) ?_
  exact ⟨passD6_036854,
    passD6_036857,
    passD6_036859,
    trivial⟩

theorem passD6_03689 :
    walk (seed 6) (test true 4) 5 0x110010110000 0x98630 = true := by
  refine descend [4, 5, 7, 10, 11] (by decide +kernel) ?_
  exact ⟨passD6_036894,
    passD6_036895,
    passD6_036897,
    passD6_03689a,
    passD6_03689b,
    trivial⟩

theorem passD6_0368 :
    walk (seed 6) (test true 4) 6 0x111010110000 0x8630 = true := by
  refine descend [4, 5, 7, 9] (by decide +kernel) ?_
  exact ⟨passD6_03684,
    passD6_03685,
    passD6_03687,
    passD6_03689,
    trivial⟩

theorem passD6_03694 :
    walk (seed 6) (test true 4) 5 0x110110100000 0x49630 = true := by
  refine descend [5, 7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨passD6_036945,
    passD6_036947,
    passD6_036948,
    passD6_03694a,
    passD6_03694b,
    trivial⟩

theorem passD6_03695 :
    walk (seed 6) (test true 4) 5 0x110110010000 0x59630 = true := by
  refine descend [4, 7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨passD6_036954,
    passD6_036957,
    passD6_036958,
    passD6_03695a,
    passD6_03695b,
    trivial⟩

theorem passD6_0369 :
    walk (seed 6) (test true 4) 6 0x110110110000 0x9630 = true := by
  refine descend [4, 5, 7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨passD6_03694,
    passD6_03695,
    passD6_03697,
    passD6_03698,
    passD6_0369a,
    passD6_0369b,
    trivial⟩

theorem passD6_036 :
    walk (seed 6) (test true 4) 7 0x111110110000 0x630 = true := by
  refine descend [4, 5, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨passD6_0364,
    passD6_0365,
    passD6_0367,
    passD6_0368,
    passD6_0369,
    trivial⟩

theorem passD6_03 :
    walk (seed 6) (test true 4) 8 0x111111110000 0x30 = true := by
  refine descend [4, 5, 6] (by decide +kernel) ?_
  exact ⟨passD6_034,
    passD6_035,
    passD6_036,
    trivial⟩

theorem passD6_0 :
    walk (seed 6) (test true 4) 9 0x111111111000 0x0 = true := by
  refine descend [3] (by decide +kernel) ?_
  exact ⟨passD6_03,
    trivial⟩

theorem fullD6 : check (seed 6) true = true :=
  passD6_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre
