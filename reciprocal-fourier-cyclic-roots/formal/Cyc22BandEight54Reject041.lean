module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project041

private def p : Plan where
  transform := Matrix.of
    ![![82394,45203,96126,99724,94491,84966,85991,11052],
      ![96506,52986,69426,81836,85070,18404,44529,51198],
      ![57948,39749,19922,88797,78490,45314,53324,16420],
      ![15675,72531,68660,12376,51656,96056,93268,89733],
      ![2220,83414,83736,99647,13288,51064,41929,24666],
      ![1019,20850,44450,98819,55572,41913,33996,3354],
      ![92408,85719,51671,78919,12443,25070,17199,36535],
      ![51795,99503,65964,39828,8954,37177,29728,67015]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![29981,57896,92877,26116,18093],
       ![75649,54680,66081,9189,11252],
       ![2953,83365,34827,24587,97141],
       ![53716,50585,65623,20846,13135],
       ![68071,90615,98563,12065,1019],
       ![76017,60100,99468,4250,98832]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 20 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 20 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 20 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 20 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 20 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 20 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 20 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 20 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 20 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 20 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 20 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 20 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 20 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 20 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 20 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 20 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 20 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 20 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 20 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 20 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 20 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 20 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 20 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 20 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 20 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 20 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 20 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 20 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 20 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 20 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 20 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 20 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 20 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 20 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 20 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 20 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 20 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 20 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 20 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 20 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 20 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 20 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 20 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 20 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 20)).det = 0) :
    Has 20 1 r := by
  refine p.certifies 20 1 full tail ?_ r zero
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

end Project041

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
