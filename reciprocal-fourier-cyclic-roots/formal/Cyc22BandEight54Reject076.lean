module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project076

private def p : Plan where
  transform := Matrix.of
    ![![1825,97225,93282,71221,92039,4147,64265,87198],
      ![74476,19936,73510,73120,55141,76504,85281,34407],
      ![55863,92228,65701,71323,89622,43548,3869,27347],
      ![17823,90584,67480,84309,63171,25788,46567,51030],
      ![49354,22017,74368,88136,84034,98126,94174,25617],
      ![80899,18290,89422,68142,58712,80344,49615,85515],
      ![54577,20544,63848,8269,42463,98878,4872,85951],
      ![65148,39140,72335,35435,14773,72620,51321,2899]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![49561,7980,51561,86153,53272],
       ![7693,21382,78145,85844,83696],
       ![99536,15578,9630,35706,49313],
       ![36925,24441,60673,9822,47561],
       ![10898,67188,81028,96054,13660],
       ![38307,5626,37055,55970,76925]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 224 else 0

private theorem full (x : Fin 11) : p.longOK 38 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 38 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 38 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 38 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 38 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 38 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 38 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 38 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 38 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 38 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 38 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 38 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 38 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 38 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 38 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 38 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 38 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 38 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 38 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 38 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 38 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 38 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 38 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 38 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 38 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 38 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 38 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 38 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 38 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 38 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 38 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 38 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 38 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 38 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 38 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 38 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 38 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 38 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 38 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 38 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 38 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 38 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 38 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 38 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 38)).det = 0) :
    Has 38 0 r := by
  refine p.certifies 38 0 full tail ?_ r zero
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

end Project076

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
