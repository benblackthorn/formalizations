module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project113

private def p : Plan where
  transform := Matrix.of
    ![![59673,92240,69744,15471,48377,8575,85293,64194],
      ![98982,79427,74873,44250,22144,32631,67504,13294],
      ![76337,68057,55492,49822,9169,86070,54587,440],
      ![67125,79600,60757,47561,9890,4418,89542,3388],
      ![35763,54619,61591,75630,96346,47466,73430,29963],
      ![98623,25528,63526,25148,22688,65300,56721,70719],
      ![83008,79158,64692,32778,68670,71365,46917,46277],
      ![80436,21326,49280,9313,22689,84139,25961,71698]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![99877,47192,63222,88367,51929],
       ![47772,67921,61214,72198,78508],
       ![70910,97546,56274,47259,87648],
       ![26932,1736,73515,84956,27400],
       ![49178,79080,69307,39939,32206],
       ![5303,6497,76431,67244,22281]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 56 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 56 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 56 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 56 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 56 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 56 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 56 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 56 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 56 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 56 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 56 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 56 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 56 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 56 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 56 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 56 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 56 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 56 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 56 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 56 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 56 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 56 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 56 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 56 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 56 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 56 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 56 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 56 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 56 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 56 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 56 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 56 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 56 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 56 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 56 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 56 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 56 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 56 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 56 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 56 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 56 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 56 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 56 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 56 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 56)).det = 0) :
    Has 56 1 r := by
  refine p.certifies 56 1 full tail ?_ r zero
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

end Project113

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
