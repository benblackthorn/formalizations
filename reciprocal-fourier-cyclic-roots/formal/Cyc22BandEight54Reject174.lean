module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project174

private def p : Plan where
  transform := Matrix.of
    ![![27186,4834,82066,69904,34060,94614,55740,12127],
      ![58334,7968,2505,98595,22924,14703,57252,77791],
      ![62044,18765,40320,31489,90590,3450,81107,14862],
      ![2423,68424,75091,99985,52408,37220,5883,95202],
      ![21,90466,27058,82873,84785,39234,1352,70702],
      ![91098,37283,9370,6959,62970,4065,73192,29874],
      ![13429,72742,28907,32788,26099,35162,72265,76910],
      ![45439,99482,34656,77362,26128,71525,53173,22496]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![22722,33645,36291,55342,20148],
       ![34762,87390,800,78097,50747],
       ![60850,18702,87320,26268,98021],
       ![48168,95460,35891,7873,16352],
       ![99055,36061,91897,45713,84136],
       ![34415,28714,47773,86679,30568]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 279 else 0

private theorem full (x : Fin 11) : p.longOK 87 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 87 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 87 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 87 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 87 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 87 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 87 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 87 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 87 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 87 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 87 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 87 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 87 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 87 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 87 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 87 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 87 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 87 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 87 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 87 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 87 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 87 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 87 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 87 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 87 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 87 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 87 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 87 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 87 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 87 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 87 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 87 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 87 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 87 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 87 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 87 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 87 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 87 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 87 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 87 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 87 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 87 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 87 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 87 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 87)).det = 0) :
    Has 87 0 r := by
  refine p.certifies 87 0 full tail ?_ r zero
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

end Project174

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
