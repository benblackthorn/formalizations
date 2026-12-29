module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project011

private def p : Plan where
  transform := Matrix.of
    ![![70878,13053,14610,40826,10620,23293,32479,94215],
      ![19508,50828,90713,56896,82028,52854,20913,26224],
      ![5571,83644,30240,11618,68909,15334,65626,19031],
      ![9519,23536,26825,89745,50357,47706,51520,765],
      ![3792,14331,71051,50960,9853,73520,97379,79078],
      ![43336,29632,99518,20660,6836,73546,69158,57278],
      ![65632,86944,11242,84013,52142,26273,55069,18649],
      ![81738,97996,55765,45246,19228,87438,7820,4733]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![56112,11397,3714,93435,35325],
       ![19174,66089,14044,65501,35175],
       ![59678,71142,11856,47048,10259],
       ![41406,94371,79807,20902,63488],
       ![26969,54683,27539,45742,45050],
       ![18084,3541,5382,37080,35905]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 5 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 5 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 5 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 5 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 5 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 5 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 5 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 5 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 5 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 5 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 5 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 5 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 5 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 5 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 5 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 5 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 5 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 5 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 5 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 5 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 5 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 5 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 5 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 5 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 5 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 5 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 5 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 5 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 5 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 5 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 5 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 5 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 5 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 5 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 5 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 5 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 5 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 5 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 5 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 5 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 5 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 5 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 5 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 5 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 5)).det = 0) :
    Has 5 1 r := by
  refine p.certifies 5 1 full tail ?_ r zero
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

end Project011

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
