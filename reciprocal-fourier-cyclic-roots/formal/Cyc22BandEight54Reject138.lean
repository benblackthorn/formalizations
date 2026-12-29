module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project138

private def p : Plan where
  transform := Matrix.of
    ![![70469,99802,86444,17486,55058,85164,69704,32686],
      ![71403,1998,15014,52555,17195,27239,47281,74601],
      ![65030,56576,77375,97848,39199,16843,83606,27784],
      ![43076,41606,21149,32093,88530,20741,99382,64911],
      ![279,32699,31519,87252,16143,42926,69647,97896],
      ![85901,6196,99902,16849,45698,39358,36133,6917],
      ![60700,81673,64488,64871,36832,75711,12882,65557],
      ![3107,79414,4073,31010,1318,91982,81320,29612]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![64227,97210,1006,71970,14987],
       ![66125,89329,95105,440,33431],
       ![4680,19866,853,2261,51523],
       ![45773,82201,59115,9540,11162],
       ![62759,41911,96999,6655,54703],
       ![56408,69446,46894,9124,34175]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 257 else 0

private theorem full (x : Fin 11) : p.longOK 69 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 69 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 69 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 69 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 69 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 69 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 69 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 69 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 69 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 69 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 69 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 69 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 69 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 69 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 69 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 69 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 69 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 69 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 69 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 69 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 69 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 69 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 69 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 69 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 69 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 69 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 69 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 69 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 69 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 69 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 69 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 69 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 69 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 69 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 69 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 69 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 69 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 69 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 69 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 69 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 69 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 69 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 69 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 69 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 69)).det = 0) :
    Has 69 0 r := by
  refine p.certifies 69 0 full tail ?_ r zero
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

end Project138

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
