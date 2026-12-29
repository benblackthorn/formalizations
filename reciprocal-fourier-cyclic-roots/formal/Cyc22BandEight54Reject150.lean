module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project150

private def p : Plan where
  transform := Matrix.of
    ![![98351,31329,94103,76092,11563,19803,17685,68541],
      ![31955,67831,12082,17487,59656,59490,8949,28786],
      ![50783,19011,2140,81834,92588,55763,1483,44055],
      ![68889,81811,91657,24569,36175,14931,71874,58600],
      ![96452,14806,91702,28712,63973,77102,70466,5465],
      ![85556,81872,74403,87158,80984,68736,20162,72117],
      ![93012,53188,73215,94269,95331,18460,39206,61279],
      ![74949,50116,60653,89834,59685,85679,70148,61121]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![863,39589,45506,4149,90051],
       ![30695,37449,22597,84703,7550],
       ![27868,63516,6220,72475,46447],
       ![98887,29466,42387,11698,33336],
       ![19248,54287,66170,89168,62211],
       ![22420,75665,17101,37779,60377]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 72 else
    if x = 47 then 73 else
    if x = 60 then 74 else
    if x = 67 then 75 else
    if x = 102 then 76 else
    if x = 115 then 77 else
    if x = 122 then 78 else
    if x = 149 then 79 else
    if x = 156 then 80 else
    if x = 175 then 81 else 0

private theorem full (x : Fin 11) : p.longOK 75 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 75 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 75 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 75 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 75 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 75 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 75 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 75 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 75 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 75 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 75 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 75 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 75 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 75 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 75 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 75 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 75 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 75 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 75 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 75 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 75 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 75 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 75 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 75 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 75 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 75 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 75 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 75 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 75 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 75 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 75 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 75 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 75 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 75 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 75 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 75 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 75 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 75 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 75 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 75 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 75 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 75 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 75 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 75 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 75)).det = 0) :
    Has 75 0 r := by
  refine p.certifies 75 0 full tail ?_ r zero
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

end Project150

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
