module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project188

private def p : Plan where
  transform := Matrix.of
    ![![24545,38013,11252,59657,27328,8418,34539,34539],
      ![43643,52490,6595,38931,56959,43817,14085,50544],
      ![41718,60081,90048,23980,91729,91956,52174,15715],
      ![40081,49398,92087,77414,23966,5796,99184,99184],
      ![68678,30432,7973,63169,15305,78820,18680,82212],
      ![88418,12078,70408,91227,37184,55101,29126,29126],
      ![96599,2136,93457,5497,43289,27005,33866,33866],
      ![96274,55345,28144,40089,4213,89051,18319,54778]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![26587,15847,50542,46424,39803],
       ![49448,53598,6645,40750,10794],
       ![34695,68855,72446,84144,96400],
       ![39213,52036,10696,36747,77499],
       ![29642,47365,4562,60213,68296],
       ![20396,62271,55090,31694,7180]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 162 else
    if x = 47 then 163 else
    if x = 60 then 164 else
    if x = 67 then 165 else
    if x = 102 then 166 else
    if x = 115 then 167 else
    if x = 122 then 168 else
    if x = 149 then 169 else
    if x = 156 then 170 else
    if x = 175 then 171 else
    if x = 269 then 172 else
    if x = 402 then 173 else 0

private theorem full (x : Fin 11) : p.longOK 94 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 94 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 94 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 94 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 94 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 94 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 94 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 94 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 94 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 94 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 94 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 94 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 94 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 94 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 94 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 94 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 94 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 94 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 94 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 94 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 94 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 94 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 94 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 94 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 94 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 94 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 94 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 94 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 94 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 94 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 94 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 94 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 94 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 94 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 94 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 94 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 94 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 94 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 94 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 94 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 94 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 94 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 94 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 94 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 94)).det = 0) :
    Has 94 0 r := by
  refine p.certifies 94 0 full tail ?_ r zero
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

end Project188

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
