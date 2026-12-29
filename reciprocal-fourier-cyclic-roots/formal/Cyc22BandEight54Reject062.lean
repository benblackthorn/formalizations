module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project062

private def p : Plan where
  transform := Matrix.of
    ![![80218,99219,48163,10771,21502,30375,64754,64753],
      ![69423,54820,72152,12596,16029,69932,34365,20732],
      ![86516,84169,7400,48475,39181,26476,53533,85741],
      ![13821,61765,72267,28149,23279,23204,47330,28756],
      ![36997,68244,9204,75112,33812,60808,60855,1714],
      ![15065,43302,15365,56169,18157,51250,95390,1418],
      ![5301,37626,66004,18166,90367,4972,75833,36668],
      ![92624,50810,9418,50535,57646,32956,67895,60191]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![77312,57905,73038,14200,22889],
       ![75684,70816,36354,15731,44691],
       ![15494,46871,78449,11540,56233],
       ![32611,3837,27147,15909,78036],
       ![48832,62340,74054,83917,5616],
       ![57042,8959,12183,84988,64475]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 217 else 0

private theorem full (x : Fin 11) : p.longOK 31 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 31 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 31 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 31 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 31 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 31 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 31 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 31 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 31 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 31 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 31 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 31 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 31 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 31 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 31 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 31 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 31 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 31 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 31 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 31 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 31 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 31 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 31 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 31 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 31 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 31 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 31 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 31 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 31 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 31 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 31 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 31 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 31 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 31 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 31 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 31 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 31 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 31 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 31 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 31 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 31 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 31 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 31 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 31 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 31)).det = 0) :
    Has 31 0 r := by
  refine p.certifies 31 0 full tail ?_ r zero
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

end Project062

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
