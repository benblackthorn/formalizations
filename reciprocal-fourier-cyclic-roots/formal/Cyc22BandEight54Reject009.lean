module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project009

private def p : Plan where
  transform := Matrix.of
    ![![47808,44359,83056,48224,26531,93285,12158,44544],
      ![92735,18304,7171,90479,91284,23554,98081,78347],
      ![76825,39588,76594,22306,84660,74552,61965,63465],
      ![76647,29480,60006,65437,68403,79988,52770,67224],
      ![55262,32949,94466,40770,26531,43289,62153,44544],
      ![79570,87741,90472,18331,23859,98823,19317,81842],
      ![85819,66435,35560,36132,76027,9486,98523,91973],
      ![85281,81108,52630,78285,2669,76978,94988,28016]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![53599,39530,41582,34136,31136],
       ![65856,19155,93653,33577,87733],
       ![18872,20404,68480,53942,38285],
       ![7205,14723,54691,53974,69390],
       ![34719,28,1122,41685,22438],
       ![53599,56610,93357,61682,34726]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 128 then 286 else
    if x = 256 then 287 else
    if x = 257 then 288 else
    if x = 259 then 289 else
    if x = 262 then 290 else
    if x = 295 then 291 else
    if x = 331 then 292 else
    if x = 401 then 293 else 0

private theorem full (x : Fin 11) : p.longOK 4 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 4 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 4 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 4 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 4 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 4 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 4 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 4 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 4 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 4 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 4 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 4 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 4 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 4 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 4 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 4 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 4 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 4 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 4 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 4 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 4 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 4 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 4 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 4 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 4 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 4 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 4 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 4 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 4 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 4 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 4 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 4 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 4 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 4 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 4 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 4 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 4 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 4 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 4 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 4 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 4 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 4 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 4 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 4 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 4)).det = 0) :
    Has 4 1 r := by
  refine p.certifies 4 1 full tail ?_ r zero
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

end Project009

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
