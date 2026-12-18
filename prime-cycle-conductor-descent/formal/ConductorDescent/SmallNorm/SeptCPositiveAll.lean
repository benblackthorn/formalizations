module

import ConductorDescent.SmallNorm.SeptCPositiveAllPart1
import ConductorDescent.SmallNorm.SeptCPositiveAllPart2
import ConductorDescent.SmallNorm.SeptCPositiveAllPart3
import ConductorDescent.SmallNorm.SeptCPositiveAllPart4
import ConductorDescent.SmallNorm.SeptCPositiveAllPart5
import ConductorDescent.SmallNorm.SeptCPositiveAllPart6
import ConductorDescent.SmallNorm.SeptCPositiveAllPart7
import ConductorDescent.SmallNorm.SeptCPositiveAllPart8
public import ConductorDescent.SmallNorm.SeptCPositiveAllPart9
import ConductorDescent.SmallNorm.SeptCPositiveAllPart10
import ConductorDescent.SmallNorm.SeptCPositiveAllPart11
import ConductorDescent.SmallNorm.SeptCPositiveAllPart12
import ConductorDescent.SmallNorm.SeptCPositiveAllPart13
import ConductorDescent.SmallNorm.SeptCPositiveAllPart14
import ConductorDescent.SmallNorm.SeptCPositiveAllPart15
import ConductorDescent.SmallNorm.SeptCPositiveAllPart16
import ConductorDescent.SmallNorm.SeptCPositiveAllPart17
import ConductorDescent.SmallNorm.SeptCPositiveAllPart18
import ConductorDescent.SmallNorm.SeptCPositiveAllPart19
import ConductorDescent.SmallNorm.SeptCPositiveAllPart20
import ConductorDescent.SmallNorm.SeptCPositiveAllPart21
import ConductorDescent.SmallNorm.SeptCPositiveAllPart22
import ConductorDescent.SmallNorm.SeptCPositiveAllPart23
import ConductorDescent.SmallNorm.SeptCPositiveAllPart24
import ConductorDescent.SmallNorm.SeptCPositiveAllPart25
import ConductorDescent.SmallNorm.SeptCPositiveAllPart26
import ConductorDescent.SmallNorm.SeptCPositiveAllPart27
import ConductorDescent.SmallNorm.SeptCPositiveAllPart28
import ConductorDescent.SmallNorm.SeptCPositiveAllPart29
import ConductorDescent.SmallNorm.SeptCPositiveAllPart30
import ConductorDescent.SmallNorm.SeptCPositiveAllPart31
import ConductorDescent.SmallNorm.SeptCPositiveAllPart32
import ConductorDescent.SmallNorm.SeptCPositiveAllPart33
import ConductorDescent.SmallNorm.SeptCPositiveAllPart34
import ConductorDescent.SmallNorm.SeptCPositiveAllPart35
import ConductorDescent.SmallNorm.SeptCPositiveAllPart36
import ConductorDescent.SmallNorm.SeptCPositiveAllPart37
import ConductorDescent.SmallNorm.SeptCPositiveAllPart38

/-!
# Cyclic time, projected inventory 7

The partial words use four bits per site, earliest first.
The remaining histogram uses four bits per symbol. The number
of completions represented here is 2240.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

theorem testedC6_034569 :
    walk (seed 6) (evaluate false 6) 4 0x110110000000 0x965430 = true := by
  refine descend [7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0345697,
    testedC6_0345698,
    testedC6_034569a,
    testedC6_034569b,
    trivial⟩

theorem testedC6_03456 :
    walk (seed 6) (evaluate false 6) 5 0x111110000000 0x65430 = true := by
  refine descend [7, 8, 9] (by decide +kernel) ?_
  exact ⟨testedC6_034567,
    testedC6_034568,
    testedC6_034569,
    trivial⟩

theorem testedC6_0345 :
    walk (seed 6) (evaluate false 6) 6 0x111111000000 0x5430 = true := by
  refine descend [6] (by decide +kernel) ?_
  exact ⟨testedC6_03456,
    trivial⟩

theorem testedC6_034679 :
    walk (seed 6) (evaluate false 6) 4 0x110100100000 0x976430 = true := by
  refine descend [5, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0346795,
    testedC6_0346798,
    testedC6_034679a,
    testedC6_034679b,
    trivial⟩

theorem testedC6_03467 :
    walk (seed 6) (evaluate false 6) 5 0x111100100000 0x76430 = true := by
  refine descend [5, 8, 9] (by decide +kernel) ?_
  exact ⟨testedC6_034675,
    testedC6_034678,
    testedC6_034679,
    trivial⟩

theorem testedC6_034689 :
    walk (seed 6) (evaluate false 6) 4 0x110010100000 0x986430 = true := by
  refine descend [5, 7, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0346895,
    testedC6_0346897,
    testedC6_034689a,
    testedC6_034689b,
    trivial⟩

theorem testedC6_03468 :
    walk (seed 6) (evaluate false 6) 5 0x111010100000 0x86430 = true := by
  refine descend [5, 7, 9] (by decide +kernel) ?_
  exact ⟨testedC6_034685,
    testedC6_034687,
    testedC6_034689,
    trivial⟩

theorem testedC6_034695 :
    walk (seed 6) (evaluate false 6) 4 0x110110000000 0x596430 = true := by
  refine descend [7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0346957,
    testedC6_0346958,
    testedC6_034695a,
    testedC6_034695b,
    trivial⟩

theorem testedC6_034697 :
    walk (seed 6) (evaluate false 6) 4 0x110100100000 0x796430 = true := by
  refine descend [5, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0346975,
    testedC6_0346978,
    testedC6_034697a,
    testedC6_034697b,
    trivial⟩

theorem testedC6_0346987 :
    walk (seed 6) (evaluate false 6) 3 0x110000100000 0x7896430 = true := by
  refine descend [5, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_03469875,
    testedC6_0346987a,
    testedC6_0346987b,
    trivial⟩

theorem testedC6_034698 :
    walk (seed 6) (evaluate false 6) 4 0x110010100000 0x896430 = true := by
  refine descend [5, 7, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0346985,
    testedC6_0346987,
    testedC6_034698a,
    testedC6_034698b,
    trivial⟩

theorem testedC6_03469a :
    walk (seed 6) (evaluate false 6) 4 0x100110100000 0xa96430 = true := by
  refine descend [5, 7, 8, 11] (by decide +kernel) ?_
  exact ⟨testedC6_03469a5,
    testedC6_03469a7,
    testedC6_03469a8,
    testedC6_03469ab,
    trivial⟩

theorem testedC6_03469b :
    walk (seed 6) (evaluate false 6) 4 0x10110100000 0xb96430 = true := by
  refine descend [5, 7, 8, 10] (by decide +kernel) ?_
  exact ⟨testedC6_03469b5,
    testedC6_03469b7,
    testedC6_03469b8,
    testedC6_03469ba,
    trivial⟩

theorem testedC6_03469 :
    walk (seed 6) (evaluate false 6) 5 0x110110100000 0x96430 = true := by
  refine descend [5, 7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_034695,
    testedC6_034697,
    testedC6_034698,
    testedC6_03469a,
    testedC6_03469b,
    trivial⟩

theorem testedC6_0346 :
    walk (seed 6) (evaluate false 6) 6 0x111110100000 0x6430 = true := by
  refine descend [5, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨testedC6_03465,
    testedC6_03467,
    testedC6_03468,
    testedC6_03469,
    trivial⟩

theorem testedC6_034 :
    walk (seed 6) (evaluate false 6) 7 0x111111100000 0x430 = true := by
  refine descend [5, 6] (by decide +kernel) ?_
  exact ⟨testedC6_0345,
    testedC6_0346,
    trivial⟩

theorem testedC6_035468 :
    walk (seed 6) (evaluate false 6) 4 0x111010000000 0x864530 = true := by
  refine descend [7, 9] (by decide +kernel) ?_
  exact ⟨testedC6_0354687,
    testedC6_0354689,
    trivial⟩

theorem testedC6_035469 :
    walk (seed 6) (evaluate false 6) 4 0x110110000000 0x964530 = true := by
  refine descend [7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0354697,
    testedC6_0354698,
    testedC6_035469a,
    testedC6_035469b,
    trivial⟩

theorem testedC6_03546 :
    walk (seed 6) (evaluate false 6) 5 0x111110000000 0x64530 = true := by
  refine descend [7, 8, 9] (by decide +kernel) ?_
  exact ⟨testedC6_035467,
    testedC6_035468,
    testedC6_035469,
    trivial⟩

theorem testedC6_0354 :
    walk (seed 6) (evaluate false 6) 6 0x111111000000 0x4530 = true := by
  refine descend [6] (by decide +kernel) ?_
  exact ⟨testedC6_03546,
    trivial⟩

theorem testedC6_035679 :
    walk (seed 6) (evaluate false 6) 4 0x110100010000 0x976530 = true := by
  refine descend [4, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0356794,
    testedC6_0356798,
    testedC6_035679a,
    testedC6_035679b,
    trivial⟩

theorem testedC6_03567 :
    walk (seed 6) (evaluate false 6) 5 0x111100010000 0x76530 = true := by
  refine descend [4, 8, 9] (by decide +kernel) ?_
  exact ⟨testedC6_035674,
    testedC6_035678,
    testedC6_035679,
    trivial⟩

theorem testedC6_035694 :
    walk (seed 6) (evaluate false 6) 4 0x110110000000 0x496530 = true := by
  refine descend [7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0356947,
    testedC6_0356948,
    testedC6_035694a,
    testedC6_035694b,
    trivial⟩

theorem testedC6_035697 :
    walk (seed 6) (evaluate false 6) 4 0x110100010000 0x796530 = true := by
  refine descend [4, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0356974,
    testedC6_0356978,
    testedC6_035697a,
    testedC6_035697b,
    trivial⟩

theorem testedC6_035698 :
    walk (seed 6) (evaluate false 6) 4 0x110010010000 0x896530 = true := by
  refine descend [4, 7, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0356984,
    testedC6_0356987,
    testedC6_035698a,
    testedC6_035698b,
    trivial⟩

theorem testedC6_03569a :
    walk (seed 6) (evaluate false 6) 4 0x100110010000 0xa96530 = true := by
  refine descend [4, 7, 8, 11] (by decide +kernel) ?_
  exact ⟨testedC6_03569a4,
    testedC6_03569a7,
    testedC6_03569a8,
    testedC6_03569ab,
    trivial⟩

theorem testedC6_03569b :
    walk (seed 6) (evaluate false 6) 4 0x10110010000 0xb96530 = true := by
  refine descend [4, 7, 8, 10] (by decide +kernel) ?_
  exact ⟨testedC6_03569b4,
    testedC6_03569b7,
    testedC6_03569b8,
    testedC6_03569ba,
    trivial⟩

theorem testedC6_03569 :
    walk (seed 6) (evaluate false 6) 5 0x110110010000 0x96530 = true := by
  refine descend [4, 7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_035694,
    testedC6_035697,
    testedC6_035698,
    testedC6_03569a,
    testedC6_03569b,
    trivial⟩

theorem testedC6_0356 :
    walk (seed 6) (evaluate false 6) 6 0x111110010000 0x6530 = true := by
  refine descend [4, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨testedC6_03564,
    testedC6_03567,
    testedC6_03568,
    testedC6_03569,
    trivial⟩

theorem testedC6_035 :
    walk (seed 6) (evaluate false 6) 7 0x111111010000 0x530 = true := by
  refine descend [4, 6] (by decide +kernel) ?_
  exact ⟨testedC6_0354,
    testedC6_0356,
    trivial⟩

theorem testedC6_0364 :
    walk (seed 6) (evaluate false 6) 6 0x111110100000 0x4630 = true := by
  refine descend [5, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨testedC6_03645,
    testedC6_03647,
    testedC6_03648,
    testedC6_03649,
    trivial⟩

theorem testedC6_0365 :
    walk (seed 6) (evaluate false 6) 6 0x111110010000 0x5630 = true := by
  refine descend [4, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨testedC6_03654,
    testedC6_03657,
    testedC6_03658,
    testedC6_03659,
    trivial⟩

theorem testedC6_0367459 :
    walk (seed 6) (evaluate false 6) 3 0x110100000000 0x9547630 = true := by
  refine descend [8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_03674598,
    testedC6_0367459a,
    testedC6_0367459b,
    trivial⟩

theorem testedC6_036745 :
    walk (seed 6) (evaluate false 6) 4 0x111100000000 0x547630 = true := by
  refine descend [8, 9] (by decide +kernel) ?_
  exact ⟨testedC6_0367458,
    testedC6_0367459,
    trivial⟩

theorem testedC6_03674859 :
    walk (seed 6) (evaluate false 6) 2 0x110000000000 0x95847630 = true := by
  refine descend [10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_03674859a,
    testedC6_03674859b,
    trivial⟩

theorem testedC6_0367485 :
    walk (seed 6) (evaluate false 6) 3 0x111000000000 0x5847630 = true := by
  refine descend [9] (by decide +kernel) ?_
  exact ⟨testedC6_03674859,
    trivial⟩

theorem testedC6_0367489a :
    walk (seed 6) (evaluate false 6) 2 0x100000100000 0xa9847630 = true := by
  refine descend [5, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0367489a5,
    testedC6_0367489ab,
    trivial⟩

theorem testedC6_0367489 :
    walk (seed 6) (evaluate false 6) 3 0x110000100000 0x9847630 = true := by
  refine descend [5, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_03674895,
    testedC6_0367489a,
    testedC6_0367489b,
    trivial⟩

theorem testedC6_036748 :
    walk (seed 6) (evaluate false 6) 4 0x111000100000 0x847630 = true := by
  refine descend [5, 9] (by decide +kernel) ?_
  exact ⟨testedC6_0367485,
    testedC6_0367489,
    trivial⟩

theorem testedC6_0367495 :
    walk (seed 6) (evaluate false 6) 3 0x110100000000 0x5947630 = true := by
  refine descend [8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_03674958,
    testedC6_0367495a,
    testedC6_0367495b,
    trivial⟩

theorem testedC6_0367498 :
    walk (seed 6) (evaluate false 6) 3 0x110000100000 0x8947630 = true := by
  refine descend [5, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_03674985,
    testedC6_0367498a,
    testedC6_0367498b,
    trivial⟩

theorem testedC6_036749a :
    walk (seed 6) (evaluate false 6) 3 0x100100100000 0xa947630 = true := by
  refine descend [5, 8, 11] (by decide +kernel) ?_
  exact ⟨testedC6_036749a5,
    testedC6_036749a8,
    testedC6_036749ab,
    trivial⟩

theorem testedC6_036749 :
    walk (seed 6) (evaluate false 6) 4 0x110100100000 0x947630 = true := by
  refine descend [5, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0367495,
    testedC6_0367498,
    testedC6_036749a,
    testedC6_036749b,
    trivial⟩

theorem testedC6_03674 :
    walk (seed 6) (evaluate false 6) 5 0x111100100000 0x47630 = true := by
  refine descend [5, 8, 9] (by decide +kernel) ?_
  exact ⟨testedC6_036745,
    testedC6_036748,
    testedC6_036749,
    trivial⟩

theorem testedC6_0367948 :
    walk (seed 6) (evaluate false 6) 3 0x110000100000 0x8497630 = true := by
  refine descend [5, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_03679485,
    testedC6_0367948a,
    testedC6_0367948b,
    trivial⟩

theorem testedC6_036794 :
    walk (seed 6) (evaluate false 6) 4 0x110100100000 0x497630 = true := by
  refine descend [5, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0367945,
    testedC6_0367948,
    testedC6_036794a,
    testedC6_036794b,
    trivial⟩

theorem testedC6_036795 :
    walk (seed 6) (evaluate false 6) 4 0x110100010000 0x597630 = true := by
  refine descend [4, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0367954,
    testedC6_0367958,
    testedC6_036795a,
    testedC6_036795b,
    trivial⟩

theorem testedC6_036798 :
    walk (seed 6) (evaluate false 6) 4 0x110000110000 0x897630 = true := by
  refine descend [4, 5, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_0367984,
    testedC6_0367985,
    testedC6_036798a,
    testedC6_036798b,
    trivial⟩

theorem testedC6_03679a :
    walk (seed 6) (evaluate false 6) 4 0x100100110000 0xa97630 = true := by
  refine descend [4, 5, 8, 11] (by decide +kernel) ?_
  exact ⟨testedC6_03679a4,
    testedC6_03679a5,
    testedC6_03679a8,
    testedC6_03679ab,
    trivial⟩

theorem testedC6_03679ba :
    walk (seed 6) (evaluate false 6) 3 0x100110000 0xab97630 = true := by
  refine descend [4, 5, 8] (by decide +kernel) ?_
  exact ⟨testedC6_03679ba4,
    testedC6_03679ba5,
    testedC6_03679ba8,
    trivial⟩

theorem testedC6_03679b :
    walk (seed 6) (evaluate false 6) 4 0x10100110000 0xb97630 = true := by
  refine descend [4, 5, 8, 10] (by decide +kernel) ?_
  exact ⟨testedC6_03679b4,
    testedC6_03679b5,
    testedC6_03679b8,
    testedC6_03679ba,
    trivial⟩

theorem testedC6_03679 :
    walk (seed 6) (evaluate false 6) 5 0x110100110000 0x97630 = true := by
  refine descend [4, 5, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_036794,
    testedC6_036795,
    testedC6_036798,
    testedC6_03679a,
    testedC6_03679b,
    trivial⟩

theorem testedC6_0367 :
    walk (seed 6) (evaluate false 6) 6 0x111100110000 0x7630 = true := by
  refine descend [4, 5, 8, 9] (by decide +kernel) ?_
  exact ⟨testedC6_03674,
    testedC6_03675,
    testedC6_03678,
    testedC6_03679,
    trivial⟩

theorem testedC6_0368 :
    walk (seed 6) (evaluate false 6) 6 0x111010110000 0x8630 = true := by
  refine descend [4, 5, 7, 9] (by decide +kernel) ?_
  exact ⟨testedC6_03684,
    testedC6_03685,
    testedC6_03687,
    testedC6_03689,
    trivial⟩

theorem testedC6_0369 :
    walk (seed 6) (evaluate false 6) 6 0x110110110000 0x9630 = true := by
  refine descend [4, 5, 7, 8, 10, 11] (by decide +kernel) ?_
  exact ⟨testedC6_03694,
    testedC6_03695,
    testedC6_03697,
    testedC6_03698,
    testedC6_0369a,
    testedC6_0369b,
    trivial⟩

theorem testedC6_036 :
    walk (seed 6) (evaluate false 6) 7 0x111110110000 0x630 = true := by
  refine descend [4, 5, 7, 8, 9] (by decide +kernel) ?_
  exact ⟨testedC6_0364,
    testedC6_0365,
    testedC6_0367,
    testedC6_0368,
    testedC6_0369,
    trivial⟩

theorem testedC6_03 :
    walk (seed 6) (evaluate false 6) 8 0x111111110000 0x30 = true := by
  refine descend [4, 5, 6] (by decide +kernel) ?_
  exact ⟨testedC6_034,
    testedC6_035,
    testedC6_036,
    trivial⟩

theorem testedC6_0 :
    walk (seed 6) (evaluate false 6) 9 0x111111111000 0x0 = true := by
  refine descend [3] (by decide +kernel) ?_
  exact ⟨testedC6_03,
    trivial⟩

theorem entireC6 : checkAll false 6 = true :=
  testedC6_0

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
