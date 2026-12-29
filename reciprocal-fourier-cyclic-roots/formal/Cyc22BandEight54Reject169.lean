module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project169

private def p : Plan where
  transform := Matrix.of
    ![![45726,76661,80668,50585,61149,64226,50489,52861],
      ![70366,58071,59393,58174,76381,6101,16063,13225],
      ![19140,4651,91432,63912,18043,66828,89265,47542],
      ![64017,30361,23318,28799,32017,34386,25738,85572],
      ![82025,46643,36470,76899,2966,75022,94268,94482],
      ![60182,9552,31456,85366,44283,82540,20693,19141],
      ![6656,11007,69087,52361,508,73300,52466,31923],
      ![51853,63027,8140,83859,64626,97552,50982,55218]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![11972,49451,4197,46166,63931],
       ![6216,27384,4534,45267,22374],
       ![44311,88648,50959,22733,92984],
       ![12907,88844,32341,54768,64225],
       ![62639,10365,10724,92473,46481],
       ![61936,35280,97226,38565,9977]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 390 then 275 else 0

private theorem full (x : Fin 11) : p.longOK 84 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 84 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 84 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 84 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 84 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 84 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 84 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 84 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 84 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 84 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 84 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 84 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 84 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 84 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 84 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 84 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 84 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 84 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 84 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 84 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 84 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 84 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 84 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 84 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 84 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 84 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 84 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 84 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 84 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 84 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 84 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 84 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 84 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 84 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 84 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 84 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 84 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 84 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 84 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 84 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 84 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 84 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 84 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 84 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 84)).det = 0) :
    Has 84 1 r := by
  refine p.certifies 84 1 full tail ?_ r zero
  intro b
  fin_cases b
  · exact b00
  · exact b01
  · exact b02
  · exact b03
  · exact b04
  · exact b05
  · exact b06
  · exact b07
  · exact b08
  · exact b09
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b28
  · exact b29
  · exact b30
  · exact b31
  · exact b32
  · exact b33
  · exact b34
  · exact b35
  · exact b36
  · exact b37
  · exact b38
  · exact b39
  · exact b40
  · exact b41

end Project169

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
