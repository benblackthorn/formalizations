module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project115

private def p : Plan where
  transform := Matrix.of
    ![![78015,42781,52474,22407,31928,12024,94989,50265],
      ![47138,44889,95727,54872,35086,53151,21915,75419],
      ![55025,12155,32974,27068,24871,11769,84248,45083],
      ![90787,56381,55098,22484,38585,59700,77555,37167],
      ![22357,14011,69940,25328,90486,13149,56651,86588],
      ![19319,24318,26583,78002,67310,78647,41857,90243],
      ![57180,12020,1053,73780,4607,89528,76310,94066],
      ![30144,93418,66115,96023,7100,81996,46430,21124]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![11427,28671,58675,61547,65261],
       ![88596,67609,59908,80613,49986],
       ![42771,38870,56380,88927,1],
       ![37717,80519,38610,83903,69475],
       ![8043,88279,40765,11758,34729],
       ![11427,96015,45634,73215,80520]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 128 then 294 else
    if x = 256 then 295 else
    if x = 257 then 296 else
    if x = 259 then 297 else
    if x = 262 then 298 else
    if x = 295 then 299 else
    if x = 331 then 300 else
    if x = 401 then 301 else 0

private theorem full (x : Fin 11) : p.longOK 57 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 57 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 57 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 57 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 57 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 57 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 57 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 57 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 57 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 57 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 57 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 57 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 57 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 57 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 57 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 57 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 57 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 57 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 57 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 57 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 57 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 57 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 57 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 57 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 57 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 57 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 57 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 57 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 57 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 57 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 57 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 57 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 57 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 57 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 57 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 57 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 57 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 57 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 57 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 57 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 57 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 57 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 57 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 57 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 57)).det = 0) :
    Has 57 1 r := by
  refine p.certifies 57 1 full tail ?_ r zero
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

end Project115

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
