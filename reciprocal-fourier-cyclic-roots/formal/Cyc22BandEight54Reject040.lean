module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project040

private def p : Plan where
  transform := Matrix.of
    ![![6149,11812,50934,41237,4313,61310,5239,18989],
      ![87990,7828,21285,9090,31823,80723,63915,97310],
      ![97138,90566,72736,9598,70258,28759,41518,89382],
      ![58701,89776,55027,40066,93588,79186,89310,94292],
      ![32351,77308,39410,15722,89748,5201,81346,58878],
      ![18067,34155,74917,54542,52022,44758,21633,99870],
      ![56299,38744,97661,95173,47424,70640,34649,59365],
      ![43270,49775,87985,34545,10788,29387,62354,81860]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![1916,53881,41946,92675,77171],
       ![82308,99001,55987,33907,58893],
       ![76143,35534,23722,89178,34080],
       ![98069,29980,24983,32810,33252],
       ![3933,49491,15991,91334,26633],
       ![5251,62026,97671,13711,17395]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 206 else 0

private theorem full (x : Fin 11) : p.longOK 20 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 20 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 20 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 20 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 20 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 20 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 20 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 20 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 20 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 20 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 20 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 20 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 20 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 20 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 20 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 20 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 20 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 20 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 20 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 20 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 20 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 20 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 20 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 20 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 20 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 20 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 20 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 20 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 20 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 20 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 20 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 20 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 20 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 20 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 20 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 20 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 20 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 20 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 20 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 20 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 20 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 20 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 20 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 20 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 20)).det = 0) :
    Has 20 0 r := by
  refine p.certifies 20 0 full tail ?_ r zero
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

end Project040

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
