module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project108

private def p : Plan where
  transform := Matrix.of
    ![![73174,8894,63844,53407,2262,64261,94479,87608],
      ![97256,85332,48565,69750,45502,3998,54114,43521],
      ![2418,63922,7688,61585,6547,70128,95554,84913],
      ![77130,41834,79885,15240,45680,11600,55826,83931],
      ![36704,27097,41665,96767,51763,58248,7281,5960],
      ![56927,83408,7119,23185,81987,82232,51173,79325],
      ![3180,85586,95457,553,14039,98285,37239,53502],
      ![53176,3891,55741,79477,52193,11212,4298,61195]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![27006,70774,27308,48257,52108],
       ![49304,9976,5894,66675,3470],
       ![91953,39922,46799,12211,95844],
       ![89031,84961,42396,66696,58675],
       ![90554,48120,46810,24369,91047],
       ![52115,46219,30774,81764,98819]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 240 else 0

private theorem full (x : Fin 11) : p.longOK 54 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 54 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 54 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 54 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 54 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 54 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 54 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 54 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 54 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 54 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 54 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 54 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 54 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 54 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 54 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 54 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 54 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 54 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 54 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 54 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 54 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 54 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 54 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 54 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 54 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 54 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 54 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 54 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 54 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 54 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 54 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 54 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 54 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 54 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 54 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 54 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 54 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 54 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 54 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 54 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 54 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 54 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 54 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 54 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 54)).det = 0) :
    Has 54 0 r := by
  refine p.certifies 54 0 full tail ?_ r zero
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

end Project108

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
