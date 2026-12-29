module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project049

private def p : Plan where
  transform := Matrix.of
    ![![82142,19809,40424,82353,16269,79666,52077,27225],
      ![22091,18442,16316,53074,10667,60397,93021,25965],
      ![65144,32803,33789,65852,94373,8578,76239,23186],
      ![91948,9543,39796,36483,18772,50078,38072,15281],
      ![43574,14929,63058,88927,96648,63351,90870,38598],
      ![91197,24471,99134,64101,90132,71572,44719,14629],
      ![31329,34347,41292,21992,46348,724,32994,90947],
      ![72531,45638,66155,87173,26755,65598,71963,64142]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![80702,39208,91508,38823,78399],
       ![9227,51758,94029,57856,41543],
       ![36504,54436,81426,83778,44054],
       ![38698,32967,77282,11536,48942],
       ![76895,69461,27967,49116,84665],
       ![61589,70059,72451,64827,81337]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 24 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 24 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 24 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 24 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 24 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 24 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 24 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 24 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 24 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 24 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 24 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 24 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 24 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 24 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 24 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 24 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 24 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 24 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 24 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 24 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 24 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 24 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 24 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 24 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 24 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 24 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 24 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 24 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 24 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 24 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 24 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 24 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 24 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 24 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 24 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 24 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 24 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 24 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 24 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 24 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 24 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 24 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 24 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 24 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 24)).det = 0) :
    Has 24 1 r := by
  refine p.certifies 24 1 full tail ?_ r zero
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

end Project049

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
