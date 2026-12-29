module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project066

private def p : Plan where
  transform := Matrix.of
    ![![9442,87127,4619,83703,91429,87095,34304,54930],
      ![42586,61819,15519,22922,33277,78102,6448,91573],
      ![45845,46109,82188,58293,50678,60133,54416,68573],
      ![52114,4927,97656,35064,24598,24648,4823,84897],
      ![76257,32604,74303,85630,12847,56971,24369,318],
      ![32980,87844,4548,23720,94333,75944,53963,13527],
      ![45790,76960,49221,86217,19205,32377,53069,91956],
      ![94951,2574,71910,4415,73597,84685,68581,94181]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![22646,81216,47305,16510,46208],
       ![53771,28446,75925,16088,33641],
       ![76341,53692,50669,66938,16527],
       ![79396,45976,52419,81159,627],
       ![86154,20025,33754,39100,53492],
       ![20563,29297,57305,22197,90812]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 219 else 0

private theorem full (x : Fin 11) : p.longOK 33 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 33 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 33 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 33 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 33 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 33 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 33 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 33 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 33 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 33 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 33 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 33 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 33 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 33 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 33 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 33 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 33 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 33 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 33 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 33 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 33 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 33 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 33 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 33 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 33 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 33 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 33 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 33 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 33 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 33 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 33 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 33 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 33 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 33 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 33 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 33 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 33 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 33 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 33 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 33 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 33 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 33 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 33 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 33 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 33)).det = 0) :
    Has 33 0 r := by
  refine p.certifies 33 0 full tail ?_ r zero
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

end Project066

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
