module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project122

private def p : Plan where
  transform := Matrix.of
    ![![36200,43496,64351,92357,69341,9714,15477,80572],
      ![11261,1341,94681,46503,31125,85088,76851,22972],
      ![93128,18532,73347,33178,20157,17580,83898,36873],
      ![9398,36622,67594,27944,79359,37605,23756,59565],
      ![37827,86035,96693,14566,77927,51008,62931,99117],
      ![52968,62717,27644,95200,60873,90990,99183,9238],
      ![40746,51949,17440,88016,78880,69393,81753,25894],
      ![18446,99272,58205,2200,82293,38586,56106,65733]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![17780,37225,70844,66496,98442],
       ![54020,92546,93417,74699,63520],
       ![45127,94020,34427,24044,21907],
       ![56185,708,17829,54151,74495],
       ![38680,57990,8824,85060,82098],
       ![4322,63949,38353,55757,16779]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 249 else 0

private theorem full (x : Fin 11) : p.longOK 61 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 61 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 61 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 61 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 61 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 61 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 61 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 61 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 61 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 61 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 61 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 61 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 61 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 61 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 61 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 61 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 61 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 61 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 61 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 61 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 61 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 61 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 61 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 61 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 61 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 61 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 61 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 61 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 61 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 61 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 61 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 61 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 61 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 61 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 61 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 61 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 61 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 61 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 61 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 61 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 61 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 61 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 61 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 61 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 61)).det = 0) :
    Has 61 0 r := by
  refine p.certifies 61 0 full tail ?_ r zero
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

end Project122

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
