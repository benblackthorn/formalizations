module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project163

private def p : Plan where
  transform := Matrix.of
    ![![77697,55263,40876,94741,13831,38408,5653,38365],
      ![22842,631,88649,33850,90048,58216,2537,75276],
      ![33300,93171,71878,76667,37700,25051,55331,32352],
      ![32566,14009,18551,25610,32851,50205,24018,49364],
      ![31895,49951,15357,51459,17013,25036,20460,20187],
      ![63239,25793,44620,94553,83074,92846,88996,29446],
      ![31429,55127,59790,52956,21957,58627,39741,22900],
      ![7006,6028,60243,70119,3499,51575,63237,32083]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![38019,82869,44780,32162,42272],
       ![50569,16485,34459,40402,92681],
       ![95327,8504,38200,83310,95857],
       ![926,89923,62540,29404,47121],
       ![50051,88077,83611,27595,12516],
       ![15961,63620,5327,53202,96677]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 81 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 81 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 81 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 81 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 81 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 81 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 81 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 81 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 81 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 81 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 81 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 81 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 81 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 81 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 81 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 81 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 81 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 81 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 81 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 81 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 81 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 81 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 81 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 81 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 81 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 81 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 81 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 81 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 81 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 81 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 81 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 81 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 81 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 81 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 81 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 81 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 81 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 81 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 81 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 81 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 81 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 81 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 81 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 81 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 81)).det = 0) :
    Has 81 1 r := by
  refine p.certifies 81 1 full tail ?_ r zero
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

end Project163

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
