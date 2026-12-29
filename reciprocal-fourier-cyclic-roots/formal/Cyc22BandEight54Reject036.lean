module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project036

private def p : Plan where
  transform := Matrix.of
    ![![84493,75334,43834,9590,52932,19462,35967,78353],
      ![97673,38066,38165,14700,27411,99711,84050,188],
      ![25983,11574,78386,52296,6782,5017,25749,94186],
      ![41829,75008,39597,23405,12866,25797,54216,27255],
      ![49893,56564,74576,43008,74668,50485,47948,2822],
      ![8796,62732,13311,51298,16726,99367,73036,74698],
      ![91417,41784,19287,86239,79258,31629,27599,22751],
      ![99872,38902,92808,19437,29330,68496,51399,99711]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![12764,34865,30104,490,45258],
       ![56940,80969,80376,69750,67012],
       ![81259,40005,51926,41145,14470],
       ![75405,6237,31672,54034,21907],
       ![10113,1745,29239,75855,2970],
       ![92995,64906,58874,64197,30670]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 204 else 0

private theorem full (x : Fin 11) : p.longOK 18 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 18 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 18 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 18 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 18 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 18 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 18 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 18 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 18 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 18 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 18 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 18 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 18 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 18 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 18 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 18 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 18 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 18 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 18 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 18 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 18 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 18 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 18 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 18 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 18 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 18 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 18 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 18 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 18 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 18 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 18 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 18 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 18 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 18 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 18 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 18 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 18 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 18 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 18 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 18 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 18 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 18 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 18 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 18 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 18)).det = 0) :
    Has 18 0 r := by
  refine p.certifies 18 0 full tail ?_ r zero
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

end Project036

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
