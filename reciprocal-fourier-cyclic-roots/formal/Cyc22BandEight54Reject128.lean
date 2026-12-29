module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project128

private def p : Plan where
  transform := Matrix.of
    ![![884,32998,31811,45687,60890,16704,83234,34369],
      ![50890,12501,80964,55617,17554,56103,9610,9610],
      ![33173,64705,4062,9009,33740,80005,61872,61872],
      ![65040,89778,83145,89669,87798,97166,45266,94131],
      ![37334,84088,94696,76077,16554,61318,52138,1012],
      ![98285,8362,10656,56909,86019,57889,9064,9064],
      ![26867,40996,85987,38110,72874,41441,15436,15436],
      ![87492,66536,8643,28886,24535,89329,23353,74479]]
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
    if x = 27 then 0 else
    if x = 47 then 1 else
    if x = 60 then 2 else
    if x = 67 then 3 else
    if x = 102 then 4 else
    if x = 115 then 5 else
    if x = 122 then 6 else
    if x = 149 then 7 else
    if x = 156 then 8 else
    if x = 175 then 9 else 0

private theorem full (x : Fin 11) : p.longOK 64 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 64 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 64 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 64 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 64 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 64 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 64 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 64 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 64 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 64 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 64 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 64 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 64 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 64 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 64 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 64 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 64 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 64 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 64 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 64 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 64 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 64 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 64 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 64 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 64 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 64 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 64 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 64 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 64 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 64 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 64 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 64 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 64 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 64 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 64 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 64 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 64 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 64 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 64 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 64 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 64 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 64 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 64 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 64 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 64)).det = 0) :
    Has 64 0 r := by
  refine p.certifies 64 0 full tail ?_ r zero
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

end Project128

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
