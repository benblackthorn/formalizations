module

import ConductorDescent.SmallNorm.FibreCPositiveAllPart1
import ConductorDescent.SmallNorm.FibreCPositiveAllPart2
import ConductorDescent.SmallNorm.FibreCPositiveAllPart3
import ConductorDescent.SmallNorm.FibreCPositiveAllPart4
import ConductorDescent.SmallNorm.FibreCPositiveAllPart5
import ConductorDescent.SmallNorm.FibreCPositiveAllPart6
import ConductorDescent.SmallNorm.FibreCPositiveAllPart7
public import ConductorDescent.SmallNorm.FibreCPositiveAllPart8

/-!
# Cyclic time, projected inventory 7

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. These
prefixes account for 2240 completions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

theorem passC6_03467 :
    walk (seed 6) (test false 4) 5 0x111100100000 0x76430 = true := by
  refine descend [5, 8, 9] (by decide +kernel) ?_
  exact ⟨passC6_034675,
    passC6_034678,
    passC6_034679,
    trivial⟩

theorem passC6_0346 :
    walk (seed 6) (test false 4) 6 0x111110100000 0x6430 = true := by
  refine descend [5, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨passC6_03465,
    passC6_03467,
    passC6_03468,
    passC6_03469,
    trivial⟩

theorem passC6_034 :
    walk (seed 6) (test false 4) 7 0x111111100000 0x430 = true := by
  refine descend [5, 6] (by decide +kernel) ?_
  exact ⟨passC6_0345,
    passC6_0346,
    trivial⟩

theorem passC6_035689 :
    walk (seed 6) (test false 4) 4 0x110010010000 0x986530 = true := by
  refine descend [4, 7, 10, 11] (by decide +kernel) ?_
  exact ⟨passC6_0356894,
    passC6_0356897,
    passC6_035689a,
    passC6_035689b,
    trivial⟩

theorem passC6_03568 :
    walk (seed 6) (test false 4) 5 0x111010010000 0x86530 = true := by
  refine descend [4, 7, 9] (by decide +kernel) ?_
  exact ⟨passC6_035684,
    passC6_035687,
    passC6_035689,
    trivial⟩

theorem passC6_0356 :
    walk (seed 6) (test false 4) 6 0x111110010000 0x6530 = true := by
  refine descend [4, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨passC6_03564,
    passC6_03567,
    passC6_03568,
    passC6_03569,
    trivial⟩

theorem passC6_035 :
    walk (seed 6) (test false 4) 7 0x111111010000 0x530 = true := by
  refine descend [4, 6] (by decide +kernel) ?_
  exact ⟨passC6_0354,
    passC6_0356,
    trivial⟩

theorem passC6_036479 :
    walk (seed 6) (test false 4) 4 0x110100100000 0x974630 = true := by
  refine descend [5, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨passC6_0364795,
    passC6_0364798,
    passC6_036479a,
    passC6_036479b,
    trivial⟩

theorem passC6_03647 :
    walk (seed 6) (test false 4) 5 0x111100100000 0x74630 = true := by
  refine descend [5, 8, 9] (by decide +kernel) ?_
  exact ⟨passC6_036475,
    passC6_036478,
    passC6_036479,
    trivial⟩

theorem passC6_0364 :
    walk (seed 6) (test false 4) 6 0x111110100000 0x4630 = true := by
  refine descend [5, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨passC6_03645,
    passC6_03647,
    passC6_03648,
    passC6_03649,
    trivial⟩

theorem passC6_03658 :
    walk (seed 6) (test false 4) 5 0x111010010000 0x85630 = true := by
  refine descend [4, 7, 9] (by decide +kernel) ?_
  exact ⟨passC6_036584,
    passC6_036587,
    passC6_036589,
    trivial⟩

theorem passC6_0365 :
    walk (seed 6) (test false 4) 6 0x111110010000 0x5630 = true := by
  refine descend [4, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨passC6_03654,
    passC6_03657,
    passC6_03658,
    passC6_03659,
    trivial⟩

theorem passC6_036749 :
    walk (seed 6) (test false 4) 4 0x110100100000 0x947630 = true := by
  refine descend [5, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨passC6_0367495,
    passC6_0367498,
    passC6_036749a,
    passC6_036749b,
    trivial⟩

theorem passC6_03674 :
    walk (seed 6) (test false 4) 5 0x111100100000 0x47630 = true := by
  refine descend [5, 8, 9] (by decide +kernel) ?_
  exact ⟨passC6_036745,
    passC6_036748,
    passC6_036749,
    trivial⟩

theorem passC6_036759 :
    walk (seed 6) (test false 4) 4 0x110100010000 0x957630 = true := by
  refine descend [4, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨passC6_0367594,
    passC6_0367598,
    passC6_036759a,
    passC6_036759b,
    trivial⟩

theorem passC6_03675 :
    walk (seed 6) (test false 4) 5 0x111100010000 0x57630 = true := by
  refine descend [4, 8, 9] (by decide +kernel) ?_
  exact ⟨passC6_036754,
    passC6_036758,
    passC6_036759,
    trivial⟩

theorem passC6_0367 :
    walk (seed 6) (test false 4) 6 0x111100110000 0x7630 = true := by
  refine descend [4, 5, 8, 9] (by decide +kernel) ?_
  exact ⟨passC6_03674,
    passC6_03675,
    passC6_03678,
    passC6_03679,
    trivial⟩

theorem passC6_036849 :
    walk (seed 6) (test false 4) 4 0x110010100000 0x948630 = true := by
  refine descend [5, 7, 10, 11] (by decide +kernel) ?_
  exact ⟨passC6_0368495,
    passC6_0368497,
    passC6_036849a,
    passC6_036849b,
    trivial⟩

theorem passC6_03684 :
    walk (seed 6) (test false 4) 5 0x111010100000 0x48630 = true := by
  refine descend [5, 7, 9] (by decide +kernel) ?_
  exact ⟨passC6_036845,
    passC6_036847,
    passC6_036849,
    trivial⟩

theorem passC6_036859 :
    walk (seed 6) (test false 4) 4 0x110010010000 0x958630 = true := by
  refine descend [4, 7, 10, 11] (by decide +kernel) ?_
  exact ⟨passC6_0368594,
    passC6_0368597,
    passC6_036859a,
    passC6_036859b,
    trivial⟩

theorem passC6_03685 :
    walk (seed 6) (test false 4) 5 0x111010010000 0x58630 = true := by
  refine descend [4, 7, 9] (by decide +kernel) ?_
  exact ⟨passC6_036854,
    passC6_036857,
    passC6_036859,
    trivial⟩

theorem passC6_0368 :
    walk (seed 6) (test false 4) 6 0x111010110000 0x8630 = true := by
  refine descend [4, 5, 7, 9] (by decide +kernel) ?_
  exact ⟨passC6_03684,
    passC6_03685,
    passC6_03687,
    passC6_03689,
    trivial⟩

theorem passC6_0369 :
    walk (seed 6) (test false 4) 6 0x110110110000 0x9630 = true := by
  refine descend [4, 5, 7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨passC6_03694,
    passC6_03695,
    passC6_03697,
    passC6_03698,
    passC6_0369a,
    passC6_0369b,
    trivial⟩

theorem passC6_036 :
    walk (seed 6) (test false 4) 7 0x111110110000 0x630 = true := by
  refine descend [4, 5, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨passC6_0364,
    passC6_0365,
    passC6_0367,
    passC6_0368,
    passC6_0369,
    trivial⟩

theorem passC6_03 :
    walk (seed 6) (test false 4) 8 0x111111110000 0x30 = true := by
  refine descend [4, 5, 6] (by decide +kernel) ?_
  exact ⟨passC6_034,
    passC6_035,
    passC6_036,
    trivial⟩

theorem passC6_0 :
    walk (seed 6) (test false 4) 9 0x111111111000 0x0 = true := by
  refine descend [3] (by decide +kernel) ?_
  exact ⟨passC6_03,
    trivial⟩

theorem fullC6 : check (seed 6) false = true :=
  passC6_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre
