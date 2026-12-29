module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project105

private def p : Plan where
  transform := Matrix.of
    ![![78194,28219,47263,70675,12065,41395,44277,33386],
      ![4371,63982,90148,79803,66770,40258,99908,30481],
      ![56440,3650,18993,6223,67155,55418,65495,71335],
      ![60565,20432,404,9790,93075,70054,35229,99320],
      ![33794,90846,470,67907,20642,296,60699,13410],
      ![95721,96719,7220,68717,8245,16131,75838,70763],
      ![63678,67351,78520,68913,95760,71136,44581,24674],
      ![7202,28765,56955,27936,36252,5285,73928,56595]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![18981,64755,22052,99932,86142],
       ![25056,68679,33747,9931,56067],
       ![36389,88190,38118,92415,26665],
       ![53465,31693,88608,90643,28339],
       ![30522,47376,53916,59788,279],
       ![35568,99270,63531,47254,2489]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 52 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 52 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 52 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 52 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 52 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 52 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 52 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 52 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 52 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 52 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 52 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 52 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 52 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 52 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 52 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 52 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 52 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 52 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 52 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 52 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 52 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 52 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 52 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 52 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 52 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 52 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 52 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 52 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 52 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 52 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 52 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 52 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 52 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 52 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 52 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 52 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 52 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 52 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 52 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 52 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 52 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 52 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 52 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 52 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 52)).det = 0) :
    Has 52 1 r := by
  refine p.certifies 52 1 full tail ?_ r zero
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

end Project105

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
