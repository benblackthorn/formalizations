module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project123

private def p : Plan where
  transform := Matrix.of
    ![![28053,7624,76211,97230,44794,10890,13045,29995],
      ![99258,25512,69143,77411,57153,1377,21235,5892],
      ![10834,50277,18108,17981,83007,52735,70018,57454],
      ![2440,42925,37812,9527,9049,61571,71984,68189],
      ![69427,5362,39375,24317,62367,78213,93209,29425],
      ![82132,169,35966,76690,25157,70789,52430,96895],
      ![96384,38800,30097,83245,22806,78164,85780,7397],
      ![11437,29313,93252,13563,95631,46225,92254,4726]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![25744,49310,11882,18521,60777],
       ![9819,48461,98437,83996,27980],
       ![26623,74873,67091,69242,27599],
       ![68065,50381,88812,24942,17659],
       ![61647,79523,16910,73584,94180],
       ![71843,56406,50001,97192,57877]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 61 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 61 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 61 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 61 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 61 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 61 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 61 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 61 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 61 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 61 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 61 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 61 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 61 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 61 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 61 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 61 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 61 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 61 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 61 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 61 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 61 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 61 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 61 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 61 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 61 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 61 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 61 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 61 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 61 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 61 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 61 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 61 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 61 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 61 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 61 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 61 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 61 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 61 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 61 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 61 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 61 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 61 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 61 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 61 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 61)).det = 0) :
    Has 61 1 r := by
  refine p.certifies 61 1 full tail ?_ r zero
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

end Project123

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
