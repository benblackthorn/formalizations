module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project044

private def p : Plan where
  transform := Matrix.of
    ![![76367,7621,45991,9854,71627,44890,59480,84135],
      ![85891,47710,99956,58961,80544,61819,45158,19916],
      ![24783,71045,11326,15085,7893,60240,22496,87105],
      ![62937,73606,42709,16091,39918,83029,72848,8826],
      ![67331,95272,94525,73084,14215,40550,26921,88057],
      ![32377,14718,15597,97155,58352,30740,14536,36498],
      ![71323,23891,6217,60459,67050,78362,82425,10237],
      ![78947,66101,83643,69275,60365,334,76100,65190]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![318,21465,91567,24376,98504],
       ![67732,94617,15659,79649,65404],
       ![55188,84841,38313,18406,6175],
       ![6398,30056,35474,74821,68451],
       ![74886,64085,50946,96752,10694],
       ![35568,88739,73959,14371,38713]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 208 else 0

private theorem full (x : Fin 11) : p.longOK 22 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 22 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 22 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 22 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 22 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 22 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 22 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 22 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 22 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 22 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 22 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 22 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 22 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 22 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 22 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 22 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 22 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 22 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 22 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 22 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 22 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 22 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 22 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 22 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 22 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 22 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 22 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 22 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 22 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 22 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 22 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 22 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 22 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 22 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 22 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 22 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 22 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 22 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 22 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 22 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 22 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 22 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 22 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 22 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 22)).det = 0) :
    Has 22 0 r := by
  refine p.certifies 22 0 full tail ?_ r zero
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

end Project044

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
