module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project087

private def p : Plan where
  transform := Matrix.of
    ![![45696,54832,55316,36114,54030,81995,83190,10879],
      ![47284,20703,94909,55204,8692,14354,77943,61060],
      ![81763,77177,52274,9828,73250,72817,54418,26165],
      ![82071,89873,97745,42430,26520,29552,63552,51484],
      ![32052,89063,82098,17600,84768,53515,25314,48248],
      ![28233,82531,10223,69619,40707,3787,38757,69117],
      ![54984,62130,96388,26334,16674,95179,74391,32584],
      ![27882,23646,11002,42844,95323,48765,82390,436]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![54781,37966,82403,36602,59339],
       ![11723,73818,70412,87942,72548],
       ![56897,64482,75163,56338,94154],
       ![93916,33008,95733,81315,6114],
       ![65578,92063,77186,81766,55570],
       ![17077,98626,99057,56000,12247]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 43 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 43 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 43 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 43 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 43 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 43 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 43 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 43 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 43 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 43 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 43 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 43 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 43 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 43 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 43 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 43 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 43 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 43 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 43 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 43 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 43 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 43 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 43 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 43 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 43 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 43 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 43 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 43 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 43 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 43 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 43 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 43 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 43 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 43 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 43 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 43 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 43 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 43 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 43 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 43 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 43 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 43 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 43 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 43 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 43)).det = 0) :
    Has 43 1 r := by
  refine p.certifies 43 1 full tail ?_ r zero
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

end Project087

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
