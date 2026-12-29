module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project034

private def p : Plan where
  transform := Matrix.of
    ![![49174,22067,93407,42039,67979,8234,28757,88308],
      ![26802,23491,59428,85199,28110,72019,83132,21783],
      ![40855,71185,92889,32048,18863,24872,41684,77568],
      ![33156,83239,54249,40696,85030,44862,46409,12323],
      ![83797,37962,3076,41327,98300,39787,56957,38758],
      ![30078,89805,19590,55791,89514,67934,53382,93861],
      ![15131,22160,68419,891,49578,42956,63299,37539],
      ![20981,50055,8906,1982,62581,99300,26344,29824]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![39769,90872,71599,97040,5642],
       ![80890,57848,44033,32931,79138],
       ![2590,69810,81223,26376,49280],
       ![68700,24,58322,15113,23037],
       ![66901,75849,17588,34415,96352],
       ![82081,48324,54774,56571,94355]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 203 else 0

private theorem full (x : Fin 11) : p.longOK 17 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 17 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 17 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 17 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 17 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 17 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 17 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 17 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 17 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 17 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 17 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 17 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 17 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 17 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 17 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 17 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 17 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 17 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 17 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 17 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 17 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 17 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 17 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 17 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 17 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 17 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 17 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 17 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 17 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 17 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 17 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 17 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 17 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 17 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 17 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 17 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 17 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 17 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 17 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 17 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 17 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 17 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 17 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 17 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 17)).det = 0) :
    Has 17 0 r := by
  refine p.certifies 17 0 full tail ?_ r zero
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

end Project034

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
