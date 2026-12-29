module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project136

private def p : Plan where
  transform := Matrix.of
    ![![62087,91194,56167,84608,39034,71484,30998,87217],
      ![13759,15405,57325,3872,49913,11066,18852,8208],
      ![89701,59020,82968,19737,14703,41973,60253,90820],
      ![84431,34363,3522,91765,96332,25464,89879,13737],
      ![23767,70801,27110,54308,33390,70179,76445,31485],
      ![69979,49583,18253,37296,75046,29148,25368,46306],
      ![34132,26169,42235,82648,97689,34855,3248,95104],
      ![22109,53429,12393,25730,93848,15804,94921,27087]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![11338,46267,61274,34642,68317],
       ![3382,51141,53593,39930,52878],
       ![79971,27545,73487,55349,8026],
       ![63100,50235,31403,11721,78012],
       ![25929,91139,97984,77598,4609],
       ![16261,33645,82222,80732,88130]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 256 else 0

private theorem full (x : Fin 11) : p.longOK 68 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 68 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 68 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 68 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 68 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 68 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 68 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 68 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 68 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 68 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 68 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 68 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 68 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 68 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 68 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 68 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 68 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 68 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 68 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 68 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 68 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 68 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 68 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 68 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 68 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 68 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 68 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 68 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 68 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 68 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 68 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 68 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 68 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 68 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 68 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 68 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 68 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 68 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 68 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 68 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 68 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 68 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 68 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 68 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 68)).det = 0) :
    Has 68 0 r := by
  refine p.certifies 68 0 full tail ?_ r zero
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

end Project136

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
