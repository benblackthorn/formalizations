module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project091

private def p : Plan where
  transform := Matrix.of
    ![![75891,45523,20751,83450,70928,76926,10267,28223],
      ![62542,27315,94627,61063,26782,32796,59913,55253],
      ![34326,79972,71976,58029,54669,6204,71574,70094],
      ![48965,83717,39595,17468,95616,89259,28073,59767],
      ![34963,54921,8944,88784,28064,66625,63219,27881],
      ![17018,21966,42058,46954,99003,66209,4341,89247],
      ![38360,39991,82666,35036,83668,58844,58389,99593],
      ![87900,46559,39347,9180,41225,3101,4197,69897]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![73061,49571,86206,81199,3386],
       ![53695,84870,64278,39219,91492],
       ![99365,18523,39117,12449,17956],
       ![36548,29011,93211,5996,31053],
       ![80565,95035,37508,22804,17048],
       ![56729,22962,79643,38314,39046]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 45 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 45 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 45 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 45 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 45 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 45 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 45 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 45 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 45 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 45 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 45 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 45 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 45 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 45 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 45 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 45 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 45 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 45 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 45 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 45 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 45 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 45 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 45 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 45 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 45 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 45 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 45 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 45 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 45 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 45 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 45 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 45 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 45 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 45 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 45 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 45 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 45 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 45 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 45 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 45 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 45 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 45 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 45 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 45 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 45)).det = 0) :
    Has 45 1 r := by
  refine p.certifies 45 1 full tail ?_ r zero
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

end Project091

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
