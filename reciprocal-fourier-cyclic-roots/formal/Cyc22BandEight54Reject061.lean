module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project061

private def p : Plan where
  transform := Matrix.of
    ![![67914,28178,10310,33539,39056,81025,14503,83469],
      ![99337,98572,29898,48499,26292,25576,48044,28996],
      ![47585,82572,61799,76681,28951,91036,25783,80778],
      ![29674,40251,78292,29266,66176,42847,38780,62041],
      ![81961,71288,41641,8046,75010,2804,44488,30671],
      ![9425,2268,78629,50053,68300,63454,8234,36996],
      ![75186,60988,53126,33035,6170,23912,24379,80223],
      ![88874,15847,46269,20854,90009,69310,95762,96781]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![7494,39684,12487,55296,38733],
       ![35376,35062,83149,89029,87860],
       ![33117,38242,92888,60226,97538],
       ![27811,62045,62241,76100,11232],
       ![30965,55300,96839,43874,74217],
       ![66870,53879,10455,63953,15574]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 30 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 30 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 30 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 30 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 30 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 30 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 30 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 30 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 30 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 30 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 30 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 30 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 30 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 30 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 30 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 30 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 30 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 30 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 30 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 30 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 30 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 30 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 30 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 30 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 30 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 30 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 30 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 30 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 30 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 30 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 30 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 30 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 30 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 30 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 30 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 30 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 30 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 30 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 30 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 30 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 30 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 30 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 30 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 30 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 30)).det = 0) :
    Has 30 1 r := by
  refine p.certifies 30 1 full tail ?_ r zero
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

end Project061

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
