module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project166

private def p : Plan where
  transform := Matrix.of
    ![![37334,84088,94696,76077,16554,38673,47853,98979],
      ![98285,8362,10656,56909,86019,42102,90927,90927],
      ![26867,40996,85987,38110,72874,58550,84555,84555],
      ![87492,66536,8643,28886,24535,10662,76638,25512],
      ![884,32998,31811,45687,60890,83287,16757,65622],
      ![50890,12501,80964,55617,17554,43888,90381,90381],
      ![33173,64705,4062,9009,33740,19986,38119,38119],
      ![65040,89778,83145,89669,87798,2825,54725,5860]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![47954,50390,79059,48445,20899],
       ![33724,79229,63365,4058,92886],
       ![26435,98760,8122,75019,45979],
       ![4670,44035,26574,67776,85117],
       ![38753,9095,67762,84266,79582],
       ![48445,18463,55090,20408,75500]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 92 else
    if x = 47 then 93 else
    if x = 60 then 94 else
    if x = 67 then 95 else
    if x = 102 then 96 else
    if x = 115 then 97 else
    if x = 122 then 98 else
    if x = 149 then 99 else
    if x = 156 then 100 else
    if x = 175 then 101 else 0

private theorem full (x : Fin 11) : p.longOK 83 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 83 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 83 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 83 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 83 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 83 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 83 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 83 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 83 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 83 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 83 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 83 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 83 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 83 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 83 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 83 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 83 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 83 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 83 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 83 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 83 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 83 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 83 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 83 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 83 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 83 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 83 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 83 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 83 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 83 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 83 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 83 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 83 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 83 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 83 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 83 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 83 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 83 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 83 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 83 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 83 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 83 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 83 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 83 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 83)).det = 0) :
    Has 83 0 r := by
  refine p.certifies 83 0 full tail ?_ r zero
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

end Project166

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
