module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project079

private def p : Plan where
  transform := Matrix.of
    ![![11837,1403,24150,25790,64089,14282,7009,61985],
      ![81346,81472,74276,1801,17338,69059,13878,47927],
      ![63294,35787,49163,61446,78836,19871,34260,70017],
      ![41817,39382,65559,6977,21503,83013,63820,49175],
      ![68687,82136,90652,39788,26106,47980,53928,73295],
      ![63538,8688,93736,78200,15644,93907,34249,16081],
      ![83075,9721,59834,48366,52197,78948,11619,26101],
      ![86362,41384,42585,37605,24260,92895,81210,55383]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![56676,51955,37524,12643,63440],
       ![62651,56012,63908,47506,16684],
       ![95614,49131,32479,68787,85959],
       ![79125,13974,27519,38476,95797],
       ![71866,8058,16200,6048,44109],
       ![34031,20851,22351,26521,93974]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 39 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 39 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 39 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 39 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 39 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 39 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 39 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 39 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 39 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 39 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 39 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 39 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 39 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 39 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 39 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 39 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 39 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 39 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 39 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 39 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 39 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 39 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 39 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 39 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 39 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 39 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 39 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 39 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 39 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 39 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 39 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 39 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 39 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 39 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 39 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 39 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 39 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 39 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 39 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 39 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 39 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 39 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 39 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 39 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 39)).det = 0) :
    Has 39 1 r := by
  refine p.certifies 39 1 full tail ?_ r zero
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

end Project079

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
