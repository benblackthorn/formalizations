module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project057

private def p : Plan where
  transform := Matrix.of
    ![![16466,37841,76178,92430,81575,14288,51153,30034],
      ![52011,8211,35024,41545,45022,4261,39474,74425],
      ![87129,96574,80543,57659,35558,75979,25836,40677],
      ![97752,97206,77712,32177,20004,71688,73498,29918],
      ![19381,62195,69160,58453,56419,53819,19207,61330],
      ![42159,81240,65603,62113,33772,38180,14551,62346],
      ![975,96370,22297,53263,68183,71400,21824,65652],
      ![84092,20318,73438,2324,59431,70349,54430,35582]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![23448,99397,40681,26147,32530],
       ![56923,4979,22683,98190,78442],
       ![31282,54510,22266,99512,10043],
       ![23675,34068,25304,91449,78012],
       ![71914,79315,79854,20996,96039],
       ![73874,43990,47223,80489,2312]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 28 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 28 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 28 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 28 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 28 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 28 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 28 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 28 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 28 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 28 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 28 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 28 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 28 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 28 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 28 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 28 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 28 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 28 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 28 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 28 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 28 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 28 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 28 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 28 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 28 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 28 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 28 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 28 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 28 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 28 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 28 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 28 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 28 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 28 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 28 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 28 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 28 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 28 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 28 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 28 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 28 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 28 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 28 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 28 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 28)).det = 0) :
    Has 28 1 r := by
  refine p.certifies 28 1 full tail ?_ r zero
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

end Project057

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
