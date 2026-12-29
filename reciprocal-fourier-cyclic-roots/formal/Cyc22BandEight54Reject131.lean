module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project131

private def p : Plan where
  transform := Matrix.of
    ![![89255,35042,65314,8787,47627,45857,57522,83271],
      ![35298,78128,87954,6264,19757,56483,30528,53520],
      ![71655,29966,7622,97705,32695,30219,86298,3193],
      ![38041,55146,56897,30512,58555,67636,27302,22911],
      ![49721,6495,7137,94938,27223,31636,25749,24511],
      ![32311,94812,63503,6753,45683,74976,62156,76267],
      ![27802,10791,2375,14361,41155,89406,14809,6310],
      ![55882,89584,9171,40653,27278,3751,95600,29990]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![69280,24802,34601,68788,25720],
       ![51730,86668,93396,80194,52156],
       ![60999,2606,60081,13136,85966],
       ![73719,16273,31275,5743,48752],
       ![29381,95025,84675,1508,28955],
       ![14863,74598,95935,30612,58423]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 65 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 65 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 65 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 65 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 65 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 65 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 65 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 65 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 65 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 65 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 65 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 65 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 65 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 65 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 65 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 65 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 65 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 65 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 65 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 65 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 65 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 65 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 65 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 65 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 65 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 65 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 65 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 65 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 65 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 65 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 65 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 65 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 65 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 65 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 65 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 65 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 65 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 65 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 65 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 65 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 65 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 65 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 65 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 65 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 65)).det = 0) :
    Has 65 1 r := by
  refine p.certifies 65 1 full tail ?_ r zero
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

end Project131

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
