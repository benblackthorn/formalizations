module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project069

private def p : Plan where
  transform := Matrix.of
    ![![13266,51336,47688,13783,25527,15162,9364,27083],
      ![14781,62504,85933,12172,89526,23729,80880,60316],
      ![31366,4005,68364,80301,22693,28529,51151,27058],
      ![54735,42700,879,28871,97943,44095,32681,48361],
      ![86318,5579,42174,16177,30710,36580,98991,45386],
      ![9256,52824,71571,91789,10848,76399,83782,76107],
      ![9837,18469,30237,90517,48831,86545,65255,46091],
      ![80415,62556,53118,66354,73886,88925,77851,69562]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![43280,77695,96616,3010,28349],
       ![10407,66614,80340,13053,9400],
       ![84540,37744,2502,38204,48303],
       ![99318,26925,27662,3323,2466],
       ![13096,47719,36370,19661,51316],
       ![98910,4653,20441,704,97984]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 34 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 34 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 34 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 34 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 34 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 34 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 34 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 34 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 34 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 34 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 34 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 34 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 34 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 34 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 34 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 34 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 34 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 34 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 34 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 34 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 34 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 34 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 34 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 34 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 34 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 34 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 34 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 34 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 34 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 34 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 34 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 34 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 34 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 34 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 34 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 34 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 34 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 34 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 34 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 34 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 34 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 34 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 34 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 34 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 34)).det = 0) :
    Has 34 1 r := by
  refine p.certifies 34 1 full tail ?_ r zero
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

end Project069

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
