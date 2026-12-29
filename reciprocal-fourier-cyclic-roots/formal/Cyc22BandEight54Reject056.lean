module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project056

private def p : Plan where
  transform := Matrix.of
    ![![83235,41239,62794,49149,36248,7804,26635,92861],
      ![19630,78957,45151,96509,7452,4966,73509,73790],
      ![40240,49072,35918,63461,44884,94248,59926,12215],
      ![6882,30714,56119,90854,11407,42969,39912,21116],
      ![16747,73527,18872,51659,41467,21119,9881,66701],
      ![72400,94128,65638,88766,9533,33183,10411,25905],
      ![13317,14872,9900,52537,89540,58145,81591,80062],
      ![47523,17455,5581,7020,59442,37539,98099,27314]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![25943,49435,54930,60341,92494],
       ![8883,47233,71256,57504,16848],
       ![65052,33685,44468,45022,33054],
       ![8990,59993,78339,50762,89345],
       ![14681,92032,18907,7313,11150],
       ![92098,71259,22869,19723,55845]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 214 else 0

private theorem full (x : Fin 11) : p.longOK 28 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 28 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 28 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 28 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 28 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 28 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 28 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 28 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 28 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 28 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 28 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 28 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 28 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 28 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 28 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 28 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 28 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 28 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 28 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 28 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 28 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 28 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 28 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 28 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 28 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 28 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 28 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 28 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 28 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 28 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 28 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 28 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 28 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 28 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 28 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 28 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 28 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 28 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 28 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 28 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 28 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 28 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 28 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 28 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 28)).det = 0) :
    Has 28 0 r := by
  refine p.certifies 28 0 full tail ?_ r zero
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

end Project056

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
