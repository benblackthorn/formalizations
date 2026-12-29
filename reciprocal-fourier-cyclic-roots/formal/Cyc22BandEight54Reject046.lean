module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project046

private def p : Plan where
  transform := Matrix.of
    ![![47762,16098,95265,28932,81879,45111,32357,52561],
      ![52959,45987,14957,483,88712,47379,47266,2230],
      ![66654,75170,13904,21802,18863,91606,44643,67322],
      ![82603,62727,75856,48774,10528,65882,75716,77869],
      ![17231,76623,48427,77168,56114,5444,71609,47348],
      ![85737,42401,50835,18866,44495,2358,88026,67246],
      ![64363,89772,16117,18785,25543,80873,73234,31277],
      ![82647,91177,84603,85163,73830,61311,67104,54111]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![31769,60878,46516,39993,93935],
       ![56469,80882,33750,13966,54306],
       ![26504,45799,36699,8799,87802],
       ![32056,92293,55962,71627,38939],
       ![44217,25083,9477,55258,93410],
       ![34393,72124,65582,28617,32321]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 209 else 0

private theorem full (x : Fin 11) : p.longOK 23 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 23 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 23 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 23 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 23 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 23 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 23 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 23 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 23 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 23 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 23 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 23 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 23 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 23 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 23 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 23 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 23 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 23 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 23 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 23 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 23 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 23 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 23 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 23 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 23 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 23 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 23 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 23 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 23 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 23 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 23 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 23 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 23 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 23 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 23 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 23 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 23 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 23 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 23 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 23 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 23 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 23 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 23 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 23 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 23)).det = 0) :
    Has 23 0 r := by
  refine p.certifies 23 0 full tail ?_ r zero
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

end Project046

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
