module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project014

private def p : Plan where
  transform := Matrix.of
    ![![95502,77107,83770,81837,11753,22056,32263,95668],
      ![76003,17110,82516,37085,87259,7898,98516,93568],
      ![46359,1258,41123,15748,95494,34672,90452,74858],
      ![32114,4516,92564,65312,5476,85361,78742,35879],
      ![26308,13482,27197,35819,47181,96433,51132,2421],
      ![65362,43740,56578,27395,6907,94068,76245,29669],
      ![15900,67322,38311,70440,8009,39127,50515,10349],
      ![42417,75438,77896,66328,37894,20349,22090,57552]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![46940,89932,6671,83293,73138],
       ![63696,46052,21283,95062,73881],
       ![75186,11921,93845,53164,65858],
       ![62365,97063,41742,11007,87797],
       ![69897,59448,69260,97674,3695],
       ![21915,92116,87916,54096,43931]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 193 else 0

private theorem full (x : Fin 11) : p.longOK 7 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 7 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 7 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 7 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 7 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 7 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 7 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 7 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 7 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 7 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 7 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 7 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 7 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 7 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 7 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 7 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 7 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 7 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 7 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 7 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 7 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 7 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 7 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 7 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 7 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 7 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 7 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 7 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 7 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 7 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 7 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 7 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 7 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 7 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 7 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 7 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 7 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 7 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 7 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 7 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 7 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 7 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 7 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 7 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 7)).det = 0) :
    Has 7 0 r := by
  refine p.certifies 7 0 full tail ?_ r zero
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

end Project014

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
